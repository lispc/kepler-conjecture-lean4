/-
P2Ls45B2 — lane `t11-222-land-w1` (2026-12-06).

Branch `s45` leaf batch 2: 150 leaves (global indices 4256–5508),
cells [24, 25, 26, 27, 28].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT24
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT25
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT26
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT27
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT28

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Ls45B2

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

namespace L4256

/-- Leaf 4256 (`s45`, depth 9), cell 24 position 180. -/
def p : Ps45 where
  lo := CT755Cell24.leafLo ⟨180, by decide⟩
  hi := CT755Cell24.leafHi ⟨180, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨180, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4256

namespace L4260

/-- Leaf 4260 (`s45`, depth 7), cell 24 position 184. -/
def p : Ps45 where
  lo := CT755Cell24.leafLo ⟨184, by decide⟩
  hi := CT755Cell24.leafHi ⟨184, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨184, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4260

namespace L4264

/-- Leaf 4264 (`s45`, depth 7), cell 24 position 188. -/
def p : Ps45 where
  lo := CT755Cell24.leafLo ⟨188, by decide⟩
  hi := CT755Cell24.leafHi ⟨188, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨188, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4264

namespace L4265

/-- Leaf 4265 (`s45`, depth 9), cell 24 position 189. -/
def p : Ps45 where
  lo := CT755Cell24.leafLo ⟨189, by decide⟩
  hi := CT755Cell24.leafHi ⟨189, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨189, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4265

namespace L4269

/-- Leaf 4269 (`s45`, depth 7), cell 24 position 193. -/
def p : Ps45 where
  lo := CT755Cell24.leafLo ⟨193, by decide⟩
  hi := CT755Cell24.leafHi ⟨193, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨193, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4269

namespace L4271

/-- Leaf 4271 (`s45`, depth 7), cell 24 position 195. -/
def p : Ps45 where
  lo := CT755Cell24.leafLo ⟨195, by decide⟩
  hi := CT755Cell24.leafHi ⟨195, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨195, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4271

namespace L4274

/-- Leaf 4274 (`s45`, depth 7), cell 24 position 198. -/
def p : Ps45 where
  lo := CT755Cell24.leafLo ⟨198, by decide⟩
  hi := CT755Cell24.leafHi ⟨198, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell24.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨198, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4274

namespace L4473

/-- Leaf 4473 (`s45`, depth 9), cell 25 position 153. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨153, by decide⟩
  hi := CT755Cell25.leafHi ⟨153, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨153, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4473

namespace L4475

/-- Leaf 4475 (`s45`, depth 9), cell 25 position 155. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨155, by decide⟩
  hi := CT755Cell25.leafHi ⟨155, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨155, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4475

namespace L4477

/-- Leaf 4477 (`s45`, depth 7), cell 25 position 157. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨157, by decide⟩
  hi := CT755Cell25.leafHi ⟨157, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨157, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4477

namespace L4478

/-- Leaf 4478 (`s45`, depth 9), cell 25 position 158. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨158, by decide⟩
  hi := CT755Cell25.leafHi ⟨158, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨158, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4478

namespace L4480

/-- Leaf 4480 (`s45`, depth 9), cell 25 position 160. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨160, by decide⟩
  hi := CT755Cell25.leafHi ⟨160, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨160, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4480

namespace L4482

/-- Leaf 4482 (`s45`, depth 7), cell 25 position 162. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨162, by decide⟩
  hi := CT755Cell25.leafHi ⟨162, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨162, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4482

namespace L4483

/-- Leaf 4483 (`s45`, depth 9), cell 25 position 163. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨163, by decide⟩
  hi := CT755Cell25.leafHi ⟨163, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨163, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4483

namespace L4485

/-- Leaf 4485 (`s45`, depth 9), cell 25 position 165. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨165, by decide⟩
  hi := CT755Cell25.leafHi ⟨165, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨165, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4485

namespace L4488

/-- Leaf 4488 (`s45`, depth 7), cell 25 position 168. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨168, by decide⟩
  hi := CT755Cell25.leafHi ⟨168, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨168, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4488

namespace L4490

/-- Leaf 4490 (`s45`, depth 7), cell 25 position 170. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨170, by decide⟩
  hi := CT755Cell25.leafHi ⟨170, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨170, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4490

namespace L4491

/-- Leaf 4491 (`s45`, depth 9), cell 25 position 171. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨171, by decide⟩
  hi := CT755Cell25.leafHi ⟨171, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨171, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4491

namespace L4493

/-- Leaf 4493 (`s45`, depth 9), cell 25 position 173. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨173, by decide⟩
  hi := CT755Cell25.leafHi ⟨173, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨173, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4493

namespace L4496

/-- Leaf 4496 (`s45`, depth 7), cell 25 position 176. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨176, by decide⟩
  hi := CT755Cell25.leafHi ⟨176, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨176, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4496

namespace L4498

/-- Leaf 4498 (`s45`, depth 7), cell 25 position 178. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨178, by decide⟩
  hi := CT755Cell25.leafHi ⟨178, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨178, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4498

namespace L4534

/-- Leaf 4534 (`s45`, depth 9), cell 25 position 214. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨214, by decide⟩
  hi := CT755Cell25.leafHi ⟨214, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨214, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4534

namespace L4536

/-- Leaf 4536 (`s45`, depth 9), cell 25 position 216. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨216, by decide⟩
  hi := CT755Cell25.leafHi ⟨216, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨216, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4536

namespace L4538

/-- Leaf 4538 (`s45`, depth 7), cell 25 position 218. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨218, by decide⟩
  hi := CT755Cell25.leafHi ⟨218, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨218, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4538

namespace L4539

/-- Leaf 4539 (`s45`, depth 9), cell 25 position 219. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨219, by decide⟩
  hi := CT755Cell25.leafHi ⟨219, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨219, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4539

namespace L4541

/-- Leaf 4541 (`s45`, depth 9), cell 25 position 221. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨221, by decide⟩
  hi := CT755Cell25.leafHi ⟨221, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨221, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4541

namespace L4543

/-- Leaf 4543 (`s45`, depth 7), cell 25 position 223. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨223, by decide⟩
  hi := CT755Cell25.leafHi ⟨223, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨223, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4543

namespace L4544

/-- Leaf 4544 (`s45`, depth 9), cell 25 position 224. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨224, by decide⟩
  hi := CT755Cell25.leafHi ⟨224, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨224, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4544

namespace L4547

/-- Leaf 4547 (`s45`, depth 9), cell 25 position 227. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨227, by decide⟩
  hi := CT755Cell25.leafHi ⟨227, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨227, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4547

namespace L4550

/-- Leaf 4550 (`s45`, depth 7), cell 25 position 230. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨230, by decide⟩
  hi := CT755Cell25.leafHi ⟨230, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨230, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4550

namespace L4553

/-- Leaf 4553 (`s45`, depth 7), cell 25 position 233. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨233, by decide⟩
  hi := CT755Cell25.leafHi ⟨233, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨233, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4553

namespace L4554

/-- Leaf 4554 (`s45`, depth 9), cell 25 position 234. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨234, by decide⟩
  hi := CT755Cell25.leafHi ⟨234, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨234, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4554

namespace L4557

/-- Leaf 4557 (`s45`, depth 9), cell 25 position 237. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨237, by decide⟩
  hi := CT755Cell25.leafHi ⟨237, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨237, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4557

namespace L4560

/-- Leaf 4560 (`s45`, depth 7), cell 25 position 240. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨240, by decide⟩
  hi := CT755Cell25.leafHi ⟨240, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨240, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4560

namespace L4563

/-- Leaf 4563 (`s45`, depth 7), cell 25 position 243. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨243, by decide⟩
  hi := CT755Cell25.leafHi ⟨243, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨243, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4563

namespace L4565

/-- Leaf 4565 (`s45`, depth 7), cell 25 position 245. -/
def p : Ps45 where
  lo := CT755Cell25.leafLo ⟨245, by decide⟩
  hi := CT755Cell25.leafHi ⟨245, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell25.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨245, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4565

namespace L4900

/-- Leaf 4900 (`s45`, depth 9), cell 26 position 281. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨281, by decide⟩
  hi := CT755Cell26.leafHi ⟨281, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨281, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4900

namespace L4902

/-- Leaf 4902 (`s45`, depth 9), cell 26 position 283. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨283, by decide⟩
  hi := CT755Cell26.leafHi ⟨283, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨283, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4902

namespace L4904

/-- Leaf 4904 (`s45`, depth 7), cell 26 position 285. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨285, by decide⟩
  hi := CT755Cell26.leafHi ⟨285, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨285, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4904

namespace L4905

/-- Leaf 4905 (`s45`, depth 9), cell 26 position 286. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨286, by decide⟩
  hi := CT755Cell26.leafHi ⟨286, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨286, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4905

namespace L4910

/-- Leaf 4910 (`s45`, depth 7), cell 26 position 291. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨291, by decide⟩
  hi := CT755Cell26.leafHi ⟨291, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨291, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4910

namespace L4911

/-- Leaf 4911 (`s45`, depth 9), cell 26 position 292. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨292, by decide⟩
  hi := CT755Cell26.leafHi ⟨292, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨292, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4911

namespace L4915

/-- Leaf 4915 (`s45`, depth 9), cell 26 position 296. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨296, by decide⟩
  hi := CT755Cell26.leafHi ⟨296, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨296, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4915

namespace L4919

/-- Leaf 4919 (`s45`, depth 7), cell 26 position 300. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨300, by decide⟩
  hi := CT755Cell26.leafHi ⟨300, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨300, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4919

namespace L4921

/-- Leaf 4921 (`s45`, depth 9), cell 26 position 302. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨302, by decide⟩
  hi := CT755Cell26.leafHi ⟨302, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨302, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4921

namespace L4925

/-- Leaf 4925 (`s45`, depth 9), cell 26 position 306. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨306, by decide⟩
  hi := CT755Cell26.leafHi ⟨306, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨306, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4925

namespace L4929

/-- Leaf 4929 (`s45`, depth 7), cell 26 position 310. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨310, by decide⟩
  hi := CT755Cell26.leafHi ⟨310, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨310, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4929

namespace L4930

/-- Leaf 4930 (`s45`, depth 9), cell 26 position 311. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨311, by decide⟩
  hi := CT755Cell26.leafHi ⟨311, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨311, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4930

namespace L4934

/-- Leaf 4934 (`s45`, depth 9), cell 26 position 315. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨315, by decide⟩
  hi := CT755Cell26.leafHi ⟨315, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨315, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4934

namespace L4938

/-- Leaf 4938 (`s45`, depth 7), cell 26 position 319. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨319, by decide⟩
  hi := CT755Cell26.leafHi ⟨319, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨319, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4938

namespace L4940

/-- Leaf 4940 (`s45`, depth 9), cell 26 position 321. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨321, by decide⟩
  hi := CT755Cell26.leafHi ⟨321, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨321, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4940

namespace L4942

/-- Leaf 4942 (`s45`, depth 7), cell 26 position 323. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨323, by decide⟩
  hi := CT755Cell26.leafHi ⟨323, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨323, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4942

namespace L4980

/-- Leaf 4980 (`s45`, depth 9), cell 26 position 361. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨361, by decide⟩
  hi := CT755Cell26.leafHi ⟨361, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨361, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4980

namespace L4983

/-- Leaf 4983 (`s45`, depth 7), cell 26 position 364. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨364, by decide⟩
  hi := CT755Cell26.leafHi ⟨364, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨364, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4983

namespace L4985

/-- Leaf 4985 (`s45`, depth 9), cell 26 position 366. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨366, by decide⟩
  hi := CT755Cell26.leafHi ⟨366, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨366, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4985

namespace L4990

/-- Leaf 4990 (`s45`, depth 7), cell 26 position 371. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨371, by decide⟩
  hi := CT755Cell26.leafHi ⟨371, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨371, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4990

namespace L4992

/-- Leaf 4992 (`s45`, depth 9), cell 26 position 373. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨373, by decide⟩
  hi := CT755Cell26.leafHi ⟨373, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨373, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4992

namespace L4997

/-- Leaf 4997 (`s45`, depth 9), cell 26 position 378. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨378, by decide⟩
  hi := CT755Cell26.leafHi ⟨378, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨378, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L4997

namespace L5001

/-- Leaf 5001 (`s45`, depth 7), cell 26 position 382. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨382, by decide⟩
  hi := CT755Cell26.leafHi ⟨382, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨382, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5001

namespace L5002

/-- Leaf 5002 (`s45`, depth 9), cell 26 position 383. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨383, by decide⟩
  hi := CT755Cell26.leafHi ⟨383, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨383, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5002

namespace L5007

/-- Leaf 5007 (`s45`, depth 7), cell 26 position 388. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨388, by decide⟩
  hi := CT755Cell26.leafHi ⟨388, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨388, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5007

namespace L5008

/-- Leaf 5008 (`s45`, depth 9), cell 26 position 389. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨389, by decide⟩
  hi := CT755Cell26.leafHi ⟨389, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨389, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5008

namespace L5011

/-- Leaf 5011 (`s45`, depth 9), cell 26 position 392. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨392, by decide⟩
  hi := CT755Cell26.leafHi ⟨392, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨392, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5011

namespace L5014

/-- Leaf 5014 (`s45`, depth 7), cell 26 position 395. -/
def p : Ps45 where
  lo := CT755Cell26.leafLo ⟨395, by decide⟩
  hi := CT755Cell26.leafHi ⟨395, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell26.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨395, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5014

namespace L5120

/-- Leaf 5120 (`s45`, depth 12), cell 27 position 59. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨59, by decide⟩
  hi := CT755Cell27.leafHi ⟨59, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨59, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5120

namespace L5122

/-- Leaf 5122 (`s45`, depth 10), cell 27 position 61. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨61, by decide⟩
  hi := CT755Cell27.leafHi ⟨61, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨61, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5122

namespace L5124

/-- Leaf 5124 (`s45`, depth 12), cell 27 position 63. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨63, by decide⟩
  hi := CT755Cell27.leafHi ⟨63, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨63, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5124

namespace L5126

/-- Leaf 5126 (`s45`, depth 10), cell 27 position 65. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨65, by decide⟩
  hi := CT755Cell27.leafHi ⟨65, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨65, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5126

namespace L5128

/-- Leaf 5128 (`s45`, depth 12), cell 27 position 67. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨67, by decide⟩
  hi := CT755Cell27.leafHi ⟨67, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨67, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5128

namespace L5130

/-- Leaf 5130 (`s45`, depth 10), cell 27 position 69. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨69, by decide⟩
  hi := CT755Cell27.leafHi ⟨69, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨69, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5130

namespace L5133

/-- Leaf 5133 (`s45`, depth 12), cell 27 position 72. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨72, by decide⟩
  hi := CT755Cell27.leafHi ⟨72, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨72, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5133

namespace L5135

/-- Leaf 5135 (`s45`, depth 10), cell 27 position 74. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨74, by decide⟩
  hi := CT755Cell27.leafHi ⟨74, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨74, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5135

namespace L5137

/-- Leaf 5137 (`s45`, depth 12), cell 27 position 76. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨76, by decide⟩
  hi := CT755Cell27.leafHi ⟨76, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨76, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5137

namespace L5139

/-- Leaf 5139 (`s45`, depth 10), cell 27 position 78. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨78, by decide⟩
  hi := CT755Cell27.leafHi ⟨78, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨78, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5139

namespace L5141

/-- Leaf 5141 (`s45`, depth 10), cell 27 position 80. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨80, by decide⟩
  hi := CT755Cell27.leafHi ⟨80, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨80, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5141

namespace L5168

/-- Leaf 5168 (`s45`, depth 12), cell 27 position 107. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨107, by decide⟩
  hi := CT755Cell27.leafHi ⟨107, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨107, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5168

namespace L5170

/-- Leaf 5170 (`s45`, depth 10), cell 27 position 109. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨109, by decide⟩
  hi := CT755Cell27.leafHi ⟨109, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨109, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5170

namespace L5172

/-- Leaf 5172 (`s45`, depth 12), cell 27 position 111. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨111, by decide⟩
  hi := CT755Cell27.leafHi ⟨111, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨111, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5172

namespace L5174

/-- Leaf 5174 (`s45`, depth 10), cell 27 position 113. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨113, by decide⟩
  hi := CT755Cell27.leafHi ⟨113, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨113, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5174

namespace L5177

/-- Leaf 5177 (`s45`, depth 10), cell 27 position 116. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨116, by decide⟩
  hi := CT755Cell27.leafHi ⟨116, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨116, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5177

namespace L5181

/-- Leaf 5181 (`s45`, depth 10), cell 27 position 120. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨120, by decide⟩
  hi := CT755Cell27.leafHi ⟨120, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨120, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5181

namespace L5209

/-- Leaf 5209 (`s45`, depth 12), cell 27 position 148. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨148, by decide⟩
  hi := CT755Cell27.leafHi ⟨148, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩),
    (⟨⟨(3406775532853 : Int), 999999999999⟩, ⟨(1703387766427 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨148, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5209

namespace L5211

/-- Leaf 5211 (`s45`, depth 10), cell 27 position 150. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨150, by decide⟩
  hi := CT755Cell27.leafHi ⟨150, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨150, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5211

namespace L5214

/-- Leaf 5214 (`s45`, depth 10), cell 27 position 153. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨153, by decide⟩
  hi := CT755Cell27.leafHi ⟨153, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨153, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5214

namespace L5217

/-- Leaf 5217 (`s45`, depth 10), cell 27 position 156. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨156, by decide⟩
  hi := CT755Cell27.leafHi ⟨156, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨156, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5217

namespace L5221

/-- Leaf 5221 (`s45`, depth 10), cell 27 position 160. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨160, by decide⟩
  hi := CT755Cell27.leafHi ⟨160, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨160, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5221

namespace L5261

/-- Leaf 5261 (`s45`, depth 10), cell 27 position 200. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨200, by decide⟩
  hi := CT755Cell27.leafHi ⟨200, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨200, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5261

namespace L5264

/-- Leaf 5264 (`s45`, depth 10), cell 27 position 203. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨203, by decide⟩
  hi := CT755Cell27.leafHi ⟨203, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨203, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5264

namespace L5268

/-- Leaf 5268 (`s45`, depth 10), cell 27 position 207. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨207, by decide⟩
  hi := CT755Cell27.leafHi ⟨207, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨207, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5268

namespace L5270

/-- Leaf 5270 (`s45`, depth 10), cell 27 position 209. -/
def p : Ps45 where
  lo := CT755Cell27.leafLo ⟨209, by decide⟩
  hi := CT755Cell27.leafHi ⟨209, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩),
    (⟨⟨(10824331877 : Int), 3124999999⟩, ⟨(3463786200641 : Int), 999999999999⟩⟩, ⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell27.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨209, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5270

namespace L5321

/-- Leaf 5321 (`s45`, depth 6), cell 28 position 0. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨0, by decide⟩
  hi := CT755Cell28.leafHi ⟨0, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨0, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5321

namespace L5323

/-- Leaf 5323 (`s45`, depth 12), cell 28 position 2. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨2, by decide⟩
  hi := CT755Cell28.leafHi ⟨2, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨2, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5323

namespace L5325

/-- Leaf 5325 (`s45`, depth 10), cell 28 position 4. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨4, by decide⟩
  hi := CT755Cell28.leafHi ⟨4, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨4, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5325

namespace L5327

/-- Leaf 5327 (`s45`, depth 12), cell 28 position 6. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨6, by decide⟩
  hi := CT755Cell28.leafHi ⟨6, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨6, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5327

namespace L5329

/-- Leaf 5329 (`s45`, depth 10), cell 28 position 8. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨8, by decide⟩
  hi := CT755Cell28.leafHi ⟨8, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨8, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5329

namespace L5331

/-- Leaf 5331 (`s45`, depth 12), cell 28 position 10. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨10, by decide⟩
  hi := CT755Cell28.leafHi ⟨10, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨10, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5331

namespace L5333

/-- Leaf 5333 (`s45`, depth 10), cell 28 position 12. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨12, by decide⟩
  hi := CT755Cell28.leafHi ⟨12, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨12, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5333

namespace L5335

/-- Leaf 5335 (`s45`, depth 10), cell 28 position 14. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨14, by decide⟩
  hi := CT755Cell28.leafHi ⟨14, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨14, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5335

namespace L5337

/-- Leaf 5337 (`s45`, depth 12), cell 28 position 16. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨16, by decide⟩
  hi := CT755Cell28.leafHi ⟨16, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨16, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5337

namespace L5339

/-- Leaf 5339 (`s45`, depth 10), cell 28 position 18. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨18, by decide⟩
  hi := CT755Cell28.leafHi ⟨18, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨18, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5339

namespace L5341

/-- Leaf 5341 (`s45`, depth 10), cell 28 position 20. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨20, by decide⟩
  hi := CT755Cell28.leafHi ⟨20, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨20, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5341

namespace L5343

/-- Leaf 5343 (`s45`, depth 10), cell 28 position 22. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨22, by decide⟩
  hi := CT755Cell28.leafHi ⟨22, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨22, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5343

namespace L5345

/-- Leaf 5345 (`s45`, depth 6), cell 28 position 24. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨24, by decide⟩
  hi := CT755Cell28.leafHi ⟨24, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨24, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5345

namespace L5346

/-- Leaf 5346 (`s45`, depth 12), cell 28 position 25. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨25, by decide⟩
  hi := CT755Cell28.leafHi ⟨25, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨25, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5346

namespace L5351

/-- Leaf 5351 (`s45`, depth 12), cell 28 position 30. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨30, by decide⟩
  hi := CT755Cell28.leafHi ⟨30, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨30, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5351

namespace L5357

/-- Leaf 5357 (`s45`, depth 10), cell 28 position 36. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨36, by decide⟩
  hi := CT755Cell28.leafHi ⟨36, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨36, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5357

namespace L5358

/-- Leaf 5358 (`s45`, depth 12), cell 28 position 37. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨37, by decide⟩
  hi := CT755Cell28.leafHi ⟨37, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨37, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5358

namespace L5361

/-- Leaf 5361 (`s45`, depth 12), cell 28 position 40. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨40, by decide⟩
  hi := CT755Cell28.leafHi ⟨40, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨40, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5361

namespace L5365

/-- Leaf 5365 (`s45`, depth 10), cell 28 position 44. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨44, by decide⟩
  hi := CT755Cell28.leafHi ⟨44, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨44, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5365

namespace L5366

/-- Leaf 5366 (`s45`, depth 12), cell 28 position 45. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨45, by decide⟩
  hi := CT755Cell28.leafHi ⟨45, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨45, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5366

namespace L5369

/-- Leaf 5369 (`s45`, depth 12), cell 28 position 48. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨48, by decide⟩
  hi := CT755Cell28.leafHi ⟨48, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨48, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5369

namespace L5373

/-- Leaf 5373 (`s45`, depth 10), cell 28 position 52. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨52, by decide⟩
  hi := CT755Cell28.leafHi ⟨52, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨52, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5373

namespace L5376

/-- Leaf 5376 (`s45`, depth 10), cell 28 position 55. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨55, by decide⟩
  hi := CT755Cell28.leafHi ⟨55, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨55, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5376

namespace L5377

/-- Leaf 5377 (`s45`, depth 12), cell 28 position 56. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨56, by decide⟩
  hi := CT755Cell28.leafHi ⟨56, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨56, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5377

namespace L5381

/-- Leaf 5381 (`s45`, depth 12), cell 28 position 60. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨60, by decide⟩
  hi := CT755Cell28.leafHi ⟨60, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨60, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5381

namespace L5385

/-- Leaf 5385 (`s45`, depth 10), cell 28 position 64. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨64, by decide⟩
  hi := CT755Cell28.leafHi ⟨64, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨64, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5385

namespace L5388

/-- Leaf 5388 (`s45`, depth 10), cell 28 position 67. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨67, by decide⟩
  hi := CT755Cell28.leafHi ⟨67, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨67, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5388

namespace L5391

/-- Leaf 5391 (`s45`, depth 10), cell 28 position 70. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨70, by decide⟩
  hi := CT755Cell28.leafHi ⟨70, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨70, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5391

namespace L5393

/-- Leaf 5393 (`s45`, depth 4), cell 28 position 72. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨72, by decide⟩
  hi := CT755Cell28.leafHi ⟨72, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(3149917 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨72, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5393

namespace L5394

/-- Leaf 5394 (`s45`, depth 6), cell 28 position 73. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨73, by decide⟩
  hi := CT755Cell28.leafHi ⟨73, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨73, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5394

namespace L5397

/-- Leaf 5397 (`s45`, depth 10), cell 28 position 76. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨76, by decide⟩
  hi := CT755Cell28.leafHi ⟨76, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨76, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5397

namespace L5404

/-- Leaf 5404 (`s45`, depth 6), cell 28 position 83. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨83, by decide⟩
  hi := CT755Cell28.leafHi ⟨83, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨83, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5404

namespace L5406

/-- Leaf 5406 (`s45`, depth 12), cell 28 position 85. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨85, by decide⟩
  hi := CT755Cell28.leafHi ⟨85, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨85, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5406

namespace L5408

/-- Leaf 5408 (`s45`, depth 10), cell 28 position 87. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨87, by decide⟩
  hi := CT755Cell28.leafHi ⟨87, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨87, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5408

namespace L5415

/-- Leaf 5415 (`s45`, depth 4), cell 28 position 94. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨94, by decide⟩
  hi := CT755Cell28.leafHi ⟨94, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(3149917 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨94, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5415

namespace L5416

/-- Leaf 5416 (`s45`, depth 6), cell 28 position 95. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨95, by decide⟩
  hi := CT755Cell28.leafHi ⟨95, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨95, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5416

namespace L5418

/-- Leaf 5418 (`s45`, depth 10), cell 28 position 97. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨97, by decide⟩
  hi := CT755Cell28.leafHi ⟨97, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨97, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5418

namespace L5426

/-- Leaf 5426 (`s45`, depth 6), cell 28 position 105. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨105, by decide⟩
  hi := CT755Cell28.leafHi ⟨105, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨105, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5426

namespace L5428

/-- Leaf 5428 (`s45`, depth 12), cell 28 position 107. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨107, by decide⟩
  hi := CT755Cell28.leafHi ⟨107, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨107, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5428

namespace L5430

/-- Leaf 5430 (`s45`, depth 10), cell 28 position 109. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨109, by decide⟩
  hi := CT755Cell28.leafHi ⟨109, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨109, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5430

namespace L5438

/-- Leaf 5438 (`s45`, depth 4), cell 28 position 117. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨117, by decide⟩
  hi := CT755Cell28.leafHi ⟨117, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(3149917 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨117, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5438

namespace L5439

/-- Leaf 5439 (`s45`, depth 6), cell 28 position 118. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨118, by decide⟩
  hi := CT755Cell28.leafHi ⟨118, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨118, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5439

namespace L5444

/-- Leaf 5444 (`s45`, depth 6), cell 28 position 123. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨123, by decide⟩
  hi := CT755Cell28.leafHi ⟨123, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨123, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5444

namespace L5449

/-- Leaf 5449 (`s45`, depth 4), cell 28 position 128. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨128, by decide⟩
  hi := CT755Cell28.leafHi ⟨128, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(3149917 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨128, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5449

namespace L5450

/-- Leaf 5450 (`s45`, depth 6), cell 28 position 129. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨129, by decide⟩
  hi := CT755Cell28.leafHi ⟨129, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨129, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5450

namespace L5453

/-- Leaf 5453 (`s45`, depth 10), cell 28 position 132. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨132, by decide⟩
  hi := CT755Cell28.leafHi ⟨132, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨132, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5453

namespace L5458

/-- Leaf 5458 (`s45`, depth 10), cell 28 position 137. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨137, by decide⟩
  hi := CT755Cell28.leafHi ⟨137, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨137, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5458

namespace L5462

/-- Leaf 5462 (`s45`, depth 6), cell 28 position 141. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨141, by decide⟩
  hi := CT755Cell28.leafHi ⟨141, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨141, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5462

namespace L5463

/-- Leaf 5463 (`s45`, depth 12), cell 28 position 142. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨142, by decide⟩
  hi := CT755Cell28.leafHi ⟨142, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨142, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5463

namespace L5465

/-- Leaf 5465 (`s45`, depth 12), cell 28 position 144. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨144, by decide⟩
  hi := CT755Cell28.leafHi ⟨144, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(328979162049 : Int), 99999999999⟩, ⟨(3289791620491 : Int), 999999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨144, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5465

namespace L5467

/-- Leaf 5467 (`s45`, depth 10), cell 28 position 146. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨146, by decide⟩
  hi := CT755Cell28.leafHi ⟨146, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨146, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5467

namespace L5472

/-- Leaf 5472 (`s45`, depth 10), cell 28 position 151. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨151, by decide⟩
  hi := CT755Cell28.leafHi ⟨151, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨151, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5472

namespace L5476

/-- Leaf 5476 (`s45`, depth 4), cell 28 position 155. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨155, by decide⟩
  hi := CT755Cell28.leafHi ⟨155, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(3149917 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨155, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5476

namespace L5477

/-- Leaf 5477 (`s45`, depth 6), cell 28 position 156. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨156, by decide⟩
  hi := CT755Cell28.leafHi ⟨156, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨156, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5477

namespace L5484

/-- Leaf 5484 (`s45`, depth 6), cell 28 position 163. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨163, by decide⟩
  hi := CT755Cell28.leafHi ⟨163, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨163, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5484

namespace L5490

/-- Leaf 5490 (`s45`, depth 4), cell 28 position 169. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨169, by decide⟩
  hi := CT755Cell28.leafHi ⟨169, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(3149917 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨169, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5490

namespace L5491

/-- Leaf 5491 (`s45`, depth 6), cell 28 position 170. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨170, by decide⟩
  hi := CT755Cell28.leafHi ⟨170, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨170, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5491

namespace L5499

/-- Leaf 5499 (`s45`, depth 6), cell 28 position 178. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨178, by decide⟩
  hi := CT755Cell28.leafHi ⟨178, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨178, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5499

namespace L5507

/-- Leaf 5507 (`s45`, depth 4), cell 28 position 186. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨186, by decide⟩
  hi := CT755Cell28.leafHi ⟨186, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(3149917 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨186, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5507

namespace L5508

/-- Leaf 5508 (`s45`, depth 6), cell 28 position 187. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨187, by decide⟩
  hi := CT755Cell28.leafHi ⟨187, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨187, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5508

end

end P2Ls45B2
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
