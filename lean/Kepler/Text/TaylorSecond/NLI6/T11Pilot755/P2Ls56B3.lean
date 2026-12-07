/-
P2Ls56B3 — lane `t11-222-land-w1` (2026-12-06).

Branch `s56` leaf batch 3: 150 leaves (global indices 4244–5289),
cells [24, 25, 26, 27].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT24
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT25
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT26
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT27

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Ls56B3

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

namespace L4244

/-- Leaf 4244 (`s56`, depth 8), cell 24 position 168. -/
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨168, by decide⟩
  hi := CT755Cell24.leafHi ⟨168, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell24.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell24.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell24.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell24.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨168, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4244

namespace L4247

/-- Leaf 4247 (`s56`, depth 9), cell 24 position 171. -/
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨171, by decide⟩
  hi := CT755Cell24.leafHi ⟨171, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell24.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell24.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell24.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell24.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨171, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4247

namespace L4250

/-- Leaf 4250 (`s56`, depth 8), cell 24 position 174. -/
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨174, by decide⟩
  hi := CT755Cell24.leafHi ⟨174, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell24.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell24.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell24.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell24.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨174, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4250

namespace L4252

/-- Leaf 4252 (`s56`, depth 8), cell 24 position 176. -/
def p : Ps56 where
  lo := CT755Cell24.leafLo ⟨176, by decide⟩
  hi := CT755Cell24.leafHi ⟨176, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell24.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell24.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell24.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell24.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨176, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4252

namespace L4355

/-- Leaf 4355 (`s56`, depth 8), cell 25 position 35. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨35, by decide⟩
  hi := CT755Cell25.leafHi ⟨35, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨35, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4355

namespace L4357

/-- Leaf 4357 (`s56`, depth 9), cell 25 position 37. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨37, by decide⟩
  hi := CT755Cell25.leafHi ⟨37, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨37, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4357

namespace L4358

/-- Leaf 4358 (`s56`, depth 8), cell 25 position 38. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨38, by decide⟩
  hi := CT755Cell25.leafHi ⟨38, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨38, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4358

namespace L4361

/-- Leaf 4361 (`s56`, depth 9), cell 25 position 41. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨41, by decide⟩
  hi := CT755Cell25.leafHi ⟨41, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨41, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4361

namespace L4362

/-- Leaf 4362 (`s56`, depth 8), cell 25 position 42. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨42, by decide⟩
  hi := CT755Cell25.leafHi ⟨42, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨42, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4362

namespace L4364

/-- Leaf 4364 (`s56`, depth 8), cell 25 position 44. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨44, by decide⟩
  hi := CT755Cell25.leafHi ⟨44, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨44, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4364

namespace L4366

/-- Leaf 4366 (`s56`, depth 8), cell 25 position 46. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨46, by decide⟩
  hi := CT755Cell25.leafHi ⟨46, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨46, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4366

namespace L4368

/-- Leaf 4368 (`s56`, depth 9), cell 25 position 48. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨48, by decide⟩
  hi := CT755Cell25.leafHi ⟨48, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨48, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4368

namespace L4369

/-- Leaf 4369 (`s56`, depth 8), cell 25 position 49. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨49, by decide⟩
  hi := CT755Cell25.leafHi ⟨49, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨49, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4369

namespace L4372

/-- Leaf 4372 (`s56`, depth 9), cell 25 position 52. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨52, by decide⟩
  hi := CT755Cell25.leafHi ⟨52, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨52, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4372

namespace L4374

/-- Leaf 4374 (`s56`, depth 8), cell 25 position 54. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨54, by decide⟩
  hi := CT755Cell25.leafHi ⟨54, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨54, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4374

namespace L4502

/-- Leaf 4502 (`s56`, depth 8), cell 25 position 182. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨182, by decide⟩
  hi := CT755Cell25.leafHi ⟨182, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨182, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4502

namespace L4505

/-- Leaf 4505 (`s56`, depth 9), cell 25 position 185. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨185, by decide⟩
  hi := CT755Cell25.leafHi ⟨185, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨185, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4505

namespace L4506

/-- Leaf 4506 (`s56`, depth 8), cell 25 position 186. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨186, by decide⟩
  hi := CT755Cell25.leafHi ⟨186, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨186, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4506

namespace L4509

/-- Leaf 4509 (`s56`, depth 9), cell 25 position 189. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨189, by decide⟩
  hi := CT755Cell25.leafHi ⟨189, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨189, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4509

namespace L4510

/-- Leaf 4510 (`s56`, depth 8), cell 25 position 190. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨190, by decide⟩
  hi := CT755Cell25.leafHi ⟨190, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨190, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4510

namespace L4512

/-- Leaf 4512 (`s56`, depth 9), cell 25 position 192. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨192, by decide⟩
  hi := CT755Cell25.leafHi ⟨192, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨192, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4512

namespace L4513

/-- Leaf 4513 (`s56`, depth 8), cell 25 position 193. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨193, by decide⟩
  hi := CT755Cell25.leafHi ⟨193, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨193, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4513

namespace L4515

/-- Leaf 4515 (`s56`, depth 9), cell 25 position 195. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨195, by decide⟩
  hi := CT755Cell25.leafHi ⟨195, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨195, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4515

namespace L4516

/-- Leaf 4516 (`s56`, depth 8), cell 25 position 196. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨196, by decide⟩
  hi := CT755Cell25.leafHi ⟨196, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨196, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4516

namespace L4519

/-- Leaf 4519 (`s56`, depth 9), cell 25 position 199. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨199, by decide⟩
  hi := CT755Cell25.leafHi ⟨199, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨199, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4519

namespace L4520

/-- Leaf 4520 (`s56`, depth 8), cell 25 position 200. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨200, by decide⟩
  hi := CT755Cell25.leafHi ⟨200, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨200, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4520

namespace L4523

/-- Leaf 4523 (`s56`, depth 9), cell 25 position 203. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨203, by decide⟩
  hi := CT755Cell25.leafHi ⟨203, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨203, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4523

namespace L4524

/-- Leaf 4524 (`s56`, depth 8), cell 25 position 204. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨204, by decide⟩
  hi := CT755Cell25.leafHi ⟨204, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨204, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4524

namespace L4526

/-- Leaf 4526 (`s56`, depth 9), cell 25 position 206. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨206, by decide⟩
  hi := CT755Cell25.leafHi ⟨206, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨206, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4526

namespace L4527

/-- Leaf 4527 (`s56`, depth 8), cell 25 position 207. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨207, by decide⟩
  hi := CT755Cell25.leafHi ⟨207, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨207, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4527

namespace L4529

/-- Leaf 4529 (`s56`, depth 9), cell 25 position 209. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨209, by decide⟩
  hi := CT755Cell25.leafHi ⟨209, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨209, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4529

namespace L4531

/-- Leaf 4531 (`s56`, depth 8), cell 25 position 211. -/
def p : Ps56 where
  lo := CT755Cell25.leafLo ⟨211, by decide⟩
  hi := CT755Cell25.leafHi ⟨211, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell25.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨211, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4531

namespace L4729

/-- Leaf 4729 (`s56`, depth 8), cell 26 position 110. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨110, by decide⟩
  hi := CT755Cell26.leafHi ⟨110, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨110, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4729

namespace L4731

/-- Leaf 4731 (`s56`, depth 8), cell 26 position 112. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨112, by decide⟩
  hi := CT755Cell26.leafHi ⟨112, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨112, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4731

namespace L4733

/-- Leaf 4733 (`s56`, depth 8), cell 26 position 114. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨114, by decide⟩
  hi := CT755Cell26.leafHi ⟨114, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨114, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4733

namespace L4736

/-- Leaf 4736 (`s56`, depth 9), cell 26 position 117. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨117, by decide⟩
  hi := CT755Cell26.leafHi ⟨117, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨117, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4736

namespace L4737

/-- Leaf 4737 (`s56`, depth 8), cell 26 position 118. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨118, by decide⟩
  hi := CT755Cell26.leafHi ⟨118, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨118, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4737

namespace L4740

/-- Leaf 4740 (`s56`, depth 9), cell 26 position 121. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨121, by decide⟩
  hi := CT755Cell26.leafHi ⟨121, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨121, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4740

namespace L4741

/-- Leaf 4741 (`s56`, depth 8), cell 26 position 122. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨122, by decide⟩
  hi := CT755Cell26.leafHi ⟨122, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨122, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4741

namespace L4745

/-- Leaf 4745 (`s56`, depth 9), cell 26 position 126. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨126, by decide⟩
  hi := CT755Cell26.leafHi ⟨126, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨126, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4745

namespace L4747

/-- Leaf 4747 (`s56`, depth 8), cell 26 position 128. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨128, by decide⟩
  hi := CT755Cell26.leafHi ⟨128, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨128, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4747

namespace L4750

/-- Leaf 4750 (`s56`, depth 9), cell 26 position 131. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨131, by decide⟩
  hi := CT755Cell26.leafHi ⟨131, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨131, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4750

namespace L4751

/-- Leaf 4751 (`s56`, depth 8), cell 26 position 132. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨132, by decide⟩
  hi := CT755Cell26.leafHi ⟨132, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨132, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4751

namespace L4754

/-- Leaf 4754 (`s56`, depth 9), cell 26 position 135. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨135, by decide⟩
  hi := CT755Cell26.leafHi ⟨135, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨135, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4754

namespace L4755

/-- Leaf 4755 (`s56`, depth 8), cell 26 position 136. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨136, by decide⟩
  hi := CT755Cell26.leafHi ⟨136, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨136, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4755

namespace L4759

/-- Leaf 4759 (`s56`, depth 9), cell 26 position 140. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨140, by decide⟩
  hi := CT755Cell26.leafHi ⟨140, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨140, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4759

namespace L4760

/-- Leaf 4760 (`s56`, depth 8), cell 26 position 141. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨141, by decide⟩
  hi := CT755Cell26.leafHi ⟨141, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨141, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4760

namespace L4764

/-- Leaf 4764 (`s56`, depth 9), cell 26 position 145. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨145, by decide⟩
  hi := CT755Cell26.leafHi ⟨145, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨145, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4764

namespace L4765

/-- Leaf 4765 (`s56`, depth 8), cell 26 position 146. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨146, by decide⟩
  hi := CT755Cell26.leafHi ⟨146, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨146, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4765

namespace L4767

/-- Leaf 4767 (`s56`, depth 9), cell 26 position 148. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨148, by decide⟩
  hi := CT755Cell26.leafHi ⟨148, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨148, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4767

namespace L4768

/-- Leaf 4768 (`s56`, depth 8), cell 26 position 149. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨149, by decide⟩
  hi := CT755Cell26.leafHi ⟨149, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨149, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4768

namespace L4770

/-- Leaf 4770 (`s56`, depth 9), cell 26 position 151. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨151, by decide⟩
  hi := CT755Cell26.leafHi ⟨151, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨151, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4770

namespace L4944

/-- Leaf 4944 (`s56`, depth 8), cell 26 position 325. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨325, by decide⟩
  hi := CT755Cell26.leafHi ⟨325, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨325, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4944

namespace L4947

/-- Leaf 4947 (`s56`, depth 8), cell 26 position 328. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨328, by decide⟩
  hi := CT755Cell26.leafHi ⟨328, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨328, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4947

namespace L4951

/-- Leaf 4951 (`s56`, depth 9), cell 26 position 332. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨332, by decide⟩
  hi := CT755Cell26.leafHi ⟨332, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨332, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4951

namespace L4952

/-- Leaf 4952 (`s56`, depth 8), cell 26 position 333. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨333, by decide⟩
  hi := CT755Cell26.leafHi ⟨333, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨333, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4952

namespace L4956

/-- Leaf 4956 (`s56`, depth 9), cell 26 position 337. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨337, by decide⟩
  hi := CT755Cell26.leafHi ⟨337, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨337, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4956

namespace L4958

/-- Leaf 4958 (`s56`, depth 8), cell 26 position 339. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨339, by decide⟩
  hi := CT755Cell26.leafHi ⟨339, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨339, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4958

namespace L4962

/-- Leaf 4962 (`s56`, depth 9), cell 26 position 343. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨343, by decide⟩
  hi := CT755Cell26.leafHi ⟨343, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨343, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4962

namespace L4964

/-- Leaf 4964 (`s56`, depth 8), cell 26 position 345. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨345, by decide⟩
  hi := CT755Cell26.leafHi ⟨345, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨345, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4964

namespace L4969

/-- Leaf 4969 (`s56`, depth 9), cell 26 position 350. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨350, by decide⟩
  hi := CT755Cell26.leafHi ⟨350, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨350, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4969

namespace L4971

/-- Leaf 4971 (`s56`, depth 8), cell 26 position 352. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨352, by decide⟩
  hi := CT755Cell26.leafHi ⟨352, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨352, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4971

namespace L4974

/-- Leaf 4974 (`s56`, depth 9), cell 26 position 355. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨355, by decide⟩
  hi := CT755Cell26.leafHi ⟨355, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨355, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4974

namespace L4975

/-- Leaf 4975 (`s56`, depth 8), cell 26 position 356. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨356, by decide⟩
  hi := CT755Cell26.leafHi ⟨356, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨356, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4975

namespace L4978

/-- Leaf 4978 (`s56`, depth 9), cell 26 position 359. -/
def p : Ps56 where
  lo := CT755Cell26.leafLo ⟨359, by decide⟩
  hi := CT755Cell26.leafHi ⟨359, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell26.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨359, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L4978

namespace L5061

/-- Leaf 5061 (`s56`, depth 5), cell 27 position 0. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨0, by decide⟩
  hi := CT755Cell27.leafHi ⟨0, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨0, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5061

namespace L5062

/-- Leaf 5062 (`s56`, depth 11), cell 27 position 1. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨1, by decide⟩
  hi := CT755Cell27.leafHi ⟨1, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨1, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5062

namespace L5066

/-- Leaf 5066 (`s56`, depth 12), cell 27 position 5. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨5, by decide⟩
  hi := CT755Cell27.leafHi ⟨5, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨5, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5066

namespace L5068

/-- Leaf 5068 (`s56`, depth 11), cell 27 position 7. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨7, by decide⟩
  hi := CT755Cell27.leafHi ⟨7, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨7, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5068

namespace L5071

/-- Leaf 5071 (`s56`, depth 12), cell 27 position 10. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨10, by decide⟩
  hi := CT755Cell27.leafHi ⟨10, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨10, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5071

namespace L5072

/-- Leaf 5072 (`s56`, depth 11), cell 27 position 11. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨11, by decide⟩
  hi := CT755Cell27.leafHi ⟨11, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨11, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5072

namespace L5076

/-- Leaf 5076 (`s56`, depth 12), cell 27 position 15. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨15, by decide⟩
  hi := CT755Cell27.leafHi ⟨15, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨15, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5076

namespace L5077

/-- Leaf 5077 (`s56`, depth 11), cell 27 position 16. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨16, by decide⟩
  hi := CT755Cell27.leafHi ⟨16, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨16, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5077

namespace L5081

/-- Leaf 5081 (`s56`, depth 12), cell 27 position 20. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨20, by decide⟩
  hi := CT755Cell27.leafHi ⟨20, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨20, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5081

namespace L5082

/-- Leaf 5082 (`s56`, depth 11), cell 27 position 21. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨21, by decide⟩
  hi := CT755Cell27.leafHi ⟨21, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨21, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5082

namespace L5087

/-- Leaf 5087 (`s56`, depth 12), cell 27 position 26. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨26, by decide⟩
  hi := CT755Cell27.leafHi ⟨26, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨26, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5087

namespace L5088

/-- Leaf 5088 (`s56`, depth 11), cell 27 position 27. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨27, by decide⟩
  hi := CT755Cell27.leafHi ⟨27, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨27, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5088

namespace L5090

/-- Leaf 5090 (`s56`, depth 12), cell 27 position 29. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨29, by decide⟩
  hi := CT755Cell27.leafHi ⟨29, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨29, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5090

namespace L5091

/-- Leaf 5091 (`s56`, depth 11), cell 27 position 30. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨30, by decide⟩
  hi := CT755Cell27.leafHi ⟨30, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨30, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5091

namespace L5094

/-- Leaf 5094 (`s56`, depth 12), cell 27 position 33. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨33, by decide⟩
  hi := CT755Cell27.leafHi ⟨33, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨33, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5094

namespace L5095

/-- Leaf 5095 (`s56`, depth 11), cell 27 position 34. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨34, by decide⟩
  hi := CT755Cell27.leafHi ⟨34, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨34, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5095

namespace L5099

/-- Leaf 5099 (`s56`, depth 12), cell 27 position 38. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨38, by decide⟩
  hi := CT755Cell27.leafHi ⟨38, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨38, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5099

namespace L5101

/-- Leaf 5101 (`s56`, depth 11), cell 27 position 40. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨40, by decide⟩
  hi := CT755Cell27.leafHi ⟨40, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨40, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5101

namespace L5103

/-- Leaf 5103 (`s56`, depth 12), cell 27 position 42. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨42, by decide⟩
  hi := CT755Cell27.leafHi ⟨42, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨42, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5103

namespace L5104

/-- Leaf 5104 (`s56`, depth 11), cell 27 position 43. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨43, by decide⟩
  hi := CT755Cell27.leafHi ⟨43, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨43, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5104

namespace L5107

/-- Leaf 5107 (`s56`, depth 12), cell 27 position 46. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨46, by decide⟩
  hi := CT755Cell27.leafHi ⟨46, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨46, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5107

namespace L5108

/-- Leaf 5108 (`s56`, depth 11), cell 27 position 47. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨47, by decide⟩
  hi := CT755Cell27.leafHi ⟨47, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨47, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5108

namespace L5110

/-- Leaf 5110 (`s56`, depth 12), cell 27 position 49. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨49, by decide⟩
  hi := CT755Cell27.leafHi ⟨49, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨49, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5110

namespace L5111

/-- Leaf 5111 (`s56`, depth 11), cell 27 position 50. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨50, by decide⟩
  hi := CT755Cell27.leafHi ⟨50, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨50, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5111

namespace L5114

/-- Leaf 5114 (`s56`, depth 12), cell 27 position 53. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨53, by decide⟩
  hi := CT755Cell27.leafHi ⟨53, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨53, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5114

namespace L5116

/-- Leaf 5116 (`s56`, depth 6), cell 27 position 55. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨55, by decide⟩
  hi := CT755Cell27.leafHi ⟨55, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨55, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5116

namespace L5117

/-- Leaf 5117 (`s56`, depth 5), cell 27 position 56. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨56, by decide⟩
  hi := CT755Cell27.leafHi ⟨56, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨56, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5117

namespace L5119

/-- Leaf 5119 (`s56`, depth 11), cell 27 position 58. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨58, by decide⟩
  hi := CT755Cell27.leafHi ⟨58, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨58, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5119

namespace L5121

/-- Leaf 5121 (`s56`, depth 12), cell 27 position 60. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨60, by decide⟩
  hi := CT755Cell27.leafHi ⟨60, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨60, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5121

namespace L5123

/-- Leaf 5123 (`s56`, depth 11), cell 27 position 62. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨62, by decide⟩
  hi := CT755Cell27.leafHi ⟨62, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨62, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5123

namespace L5125

/-- Leaf 5125 (`s56`, depth 12), cell 27 position 64. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨64, by decide⟩
  hi := CT755Cell27.leafHi ⟨64, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨64, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5125

namespace L5127

/-- Leaf 5127 (`s56`, depth 11), cell 27 position 66. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨66, by decide⟩
  hi := CT755Cell27.leafHi ⟨66, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨66, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5127

namespace L5129

/-- Leaf 5129 (`s56`, depth 12), cell 27 position 68. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨68, by decide⟩
  hi := CT755Cell27.leafHi ⟨68, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨68, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5129

namespace L5132

/-- Leaf 5132 (`s56`, depth 11), cell 27 position 71. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨71, by decide⟩
  hi := CT755Cell27.leafHi ⟨71, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨71, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5132

namespace L5134

/-- Leaf 5134 (`s56`, depth 12), cell 27 position 73. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨73, by decide⟩
  hi := CT755Cell27.leafHi ⟨73, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨73, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5134

namespace L5136

/-- Leaf 5136 (`s56`, depth 11), cell 27 position 75. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨75, by decide⟩
  hi := CT755Cell27.leafHi ⟨75, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨75, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5136

namespace L5138

/-- Leaf 5138 (`s56`, depth 12), cell 27 position 77. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨77, by decide⟩
  hi := CT755Cell27.leafHi ⟨77, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨77, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5138

namespace L5142

/-- Leaf 5142 (`s56`, depth 6), cell 27 position 81. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨81, by decide⟩
  hi := CT755Cell27.leafHi ⟨81, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨81, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5142

namespace L5143

/-- Leaf 5143 (`s56`, depth 5), cell 27 position 82. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨82, by decide⟩
  hi := CT755Cell27.leafHi ⟨82, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨82, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5143

namespace L5144

/-- Leaf 5144 (`s56`, depth 11), cell 27 position 83. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨83, by decide⟩
  hi := CT755Cell27.leafHi ⟨83, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨83, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5144

namespace L5147

/-- Leaf 5147 (`s56`, depth 12), cell 27 position 86. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨86, by decide⟩
  hi := CT755Cell27.leafHi ⟨86, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨86, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5147

namespace L5148

/-- Leaf 5148 (`s56`, depth 11), cell 27 position 87. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨87, by decide⟩
  hi := CT755Cell27.leafHi ⟨87, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨87, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5148

namespace L5151

/-- Leaf 5151 (`s56`, depth 12), cell 27 position 90. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨90, by decide⟩
  hi := CT755Cell27.leafHi ⟨90, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨90, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5151

namespace L5152

/-- Leaf 5152 (`s56`, depth 11), cell 27 position 91. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨91, by decide⟩
  hi := CT755Cell27.leafHi ⟨91, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨91, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5152

namespace L5154

/-- Leaf 5154 (`s56`, depth 11), cell 27 position 93. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨93, by decide⟩
  hi := CT755Cell27.leafHi ⟨93, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨93, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5154

namespace L5156

/-- Leaf 5156 (`s56`, depth 12), cell 27 position 95. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨95, by decide⟩
  hi := CT755Cell27.leafHi ⟨95, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨95, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5156

namespace L5165

/-- Leaf 5165 (`s56`, depth 6), cell 27 position 104. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨104, by decide⟩
  hi := CT755Cell27.leafHi ⟨104, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨104, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5165

namespace L5166

/-- Leaf 5166 (`s56`, depth 5), cell 27 position 105. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨105, by decide⟩
  hi := CT755Cell27.leafHi ⟨105, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨105, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5166

namespace L5167

/-- Leaf 5167 (`s56`, depth 11), cell 27 position 106. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨106, by decide⟩
  hi := CT755Cell27.leafHi ⟨106, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨106, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5167

namespace L5169

/-- Leaf 5169 (`s56`, depth 12), cell 27 position 108. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨108, by decide⟩
  hi := CT755Cell27.leafHi ⟨108, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨108, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5169

namespace L5171

/-- Leaf 5171 (`s56`, depth 11), cell 27 position 110. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨110, by decide⟩
  hi := CT755Cell27.leafHi ⟨110, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨110, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5171

namespace L5173

/-- Leaf 5173 (`s56`, depth 12), cell 27 position 112. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨112, by decide⟩
  hi := CT755Cell27.leafHi ⟨112, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨112, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5173

namespace L5175

/-- Leaf 5175 (`s56`, depth 11), cell 27 position 114. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨114, by decide⟩
  hi := CT755Cell27.leafHi ⟨114, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨114, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5175

namespace L5179

/-- Leaf 5179 (`s56`, depth 11), cell 27 position 118. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨118, by decide⟩
  hi := CT755Cell27.leafHi ⟨118, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨118, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5179

namespace L5185

/-- Leaf 5185 (`s56`, depth 6), cell 27 position 124. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨124, by decide⟩
  hi := CT755Cell27.leafHi ⟨124, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨124, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5185

namespace L5186

/-- Leaf 5186 (`s56`, depth 5), cell 27 position 125. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨125, by decide⟩
  hi := CT755Cell27.leafHi ⟨125, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨125, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5186

namespace L5187

/-- Leaf 5187 (`s56`, depth 11), cell 27 position 126. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨126, by decide⟩
  hi := CT755Cell27.leafHi ⟨126, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨126, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5187

namespace L5190

/-- Leaf 5190 (`s56`, depth 12), cell 27 position 129. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨129, by decide⟩
  hi := CT755Cell27.leafHi ⟨129, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨129, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5190

namespace L5191

/-- Leaf 5191 (`s56`, depth 11), cell 27 position 130. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨130, by decide⟩
  hi := CT755Cell27.leafHi ⟨130, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨130, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5191

namespace L5194

/-- Leaf 5194 (`s56`, depth 12), cell 27 position 133. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨133, by decide⟩
  hi := CT755Cell27.leafHi ⟨133, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨133, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5194

namespace L5198

/-- Leaf 5198 (`s56`, depth 11), cell 27 position 137. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨137, by decide⟩
  hi := CT755Cell27.leafHi ⟨137, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨137, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5198

namespace L5206

/-- Leaf 5206 (`s56`, depth 6), cell 27 position 145. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨145, by decide⟩
  hi := CT755Cell27.leafHi ⟨145, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨145, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5206

namespace L5207

/-- Leaf 5207 (`s56`, depth 5), cell 27 position 146. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨146, by decide⟩
  hi := CT755Cell27.leafHi ⟨146, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨146, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5207

namespace L5208

/-- Leaf 5208 (`s56`, depth 11), cell 27 position 147. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨147, by decide⟩
  hi := CT755Cell27.leafHi ⟨147, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨147, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5208

namespace L5210

/-- Leaf 5210 (`s56`, depth 12), cell 27 position 149. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨149, by decide⟩
  hi := CT755Cell27.leafHi ⟨149, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨149, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5210

namespace L5212

/-- Leaf 5212 (`s56`, depth 11), cell 27 position 151. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨151, by decide⟩
  hi := CT755Cell27.leafHi ⟨151, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨151, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5212

namespace L5215

/-- Leaf 5215 (`s56`, depth 11), cell 27 position 154. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨154, by decide⟩
  hi := CT755Cell27.leafHi ⟨154, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨154, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5215

namespace L5219

/-- Leaf 5219 (`s56`, depth 11), cell 27 position 158. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨158, by decide⟩
  hi := CT755Cell27.leafHi ⟨158, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨158, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5219

namespace L5225

/-- Leaf 5225 (`s56`, depth 6), cell 27 position 164. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨164, by decide⟩
  hi := CT755Cell27.leafHi ⟨164, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨164, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5225

namespace L5226

/-- Leaf 5226 (`s56`, depth 5), cell 27 position 165. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨165, by decide⟩
  hi := CT755Cell27.leafHi ⟨165, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨165, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5226

namespace L5232

/-- Leaf 5232 (`s56`, depth 6), cell 27 position 171. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨171, by decide⟩
  hi := CT755Cell27.leafHi ⟨171, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨171, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5232

namespace L5233

/-- Leaf 5233 (`s56`, depth 5), cell 27 position 172. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨172, by decide⟩
  hi := CT755Cell27.leafHi ⟨172, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨172, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5233

namespace L5239

/-- Leaf 5239 (`s56`, depth 6), cell 27 position 178. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨178, by decide⟩
  hi := CT755Cell27.leafHi ⟨178, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨178, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5239

namespace L5240

/-- Leaf 5240 (`s56`, depth 5), cell 27 position 179. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨179, by decide⟩
  hi := CT755Cell27.leafHi ⟨179, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨179, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5240

namespace L5241

/-- Leaf 5241 (`s56`, depth 11), cell 27 position 180. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨180, by decide⟩
  hi := CT755Cell27.leafHi ⟨180, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨180, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5241

namespace L5244

/-- Leaf 5244 (`s56`, depth 12), cell 27 position 183. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨183, by decide⟩
  hi := CT755Cell27.leafHi ⟨183, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨183, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5244

namespace L5256

/-- Leaf 5256 (`s56`, depth 6), cell 27 position 195. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨195, by decide⟩
  hi := CT755Cell27.leafHi ⟨195, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨195, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5256

namespace L5257

/-- Leaf 5257 (`s56`, depth 5), cell 27 position 196. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨196, by decide⟩
  hi := CT755Cell27.leafHi ⟨196, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨196, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5257

namespace L5259

/-- Leaf 5259 (`s56`, depth 11), cell 27 position 198. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨198, by decide⟩
  hi := CT755Cell27.leafHi ⟨198, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨198, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5259

namespace L5262

/-- Leaf 5262 (`s56`, depth 11), cell 27 position 201. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨201, by decide⟩
  hi := CT755Cell27.leafHi ⟨201, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨201, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5262

namespace L5272

/-- Leaf 5272 (`s56`, depth 6), cell 27 position 211. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨211, by decide⟩
  hi := CT755Cell27.leafHi ⟨211, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨211, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5272

namespace L5273

/-- Leaf 5273 (`s56`, depth 5), cell 27 position 212. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨212, by decide⟩
  hi := CT755Cell27.leafHi ⟨212, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨212, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5273

namespace L5280

/-- Leaf 5280 (`s56`, depth 6), cell 27 position 219. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨219, by decide⟩
  hi := CT755Cell27.leafHi ⟨219, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨219, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5280

namespace L5281

/-- Leaf 5281 (`s56`, depth 5), cell 27 position 220. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨220, by decide⟩
  hi := CT755Cell27.leafHi ⟨220, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨220, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5281

namespace L5289

/-- Leaf 5289 (`s56`, depth 6), cell 27 position 228. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨228, by decide⟩
  hi := CT755Cell27.leafHi ⟨228, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell27.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨228, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5289

end

end P2Ls56B3
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
