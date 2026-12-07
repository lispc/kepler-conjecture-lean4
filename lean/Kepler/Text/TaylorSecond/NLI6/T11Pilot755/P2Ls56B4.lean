/-
P2Ls56B4 — lane `t11-222-land-w1` (2026-12-06).

Branch `s56` leaf batch 4: 150 leaves (global indices 5290–7778),
cells [27, 28, 31, 32, 33, 34, 35, 36, 44, 45].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT27
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT28
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT31
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT32
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT33
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT34
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT35
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT36
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT44
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT45

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Ls56B4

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

namespace L5290

/-- Leaf 5290 (`s56`, depth 5), cell 27 position 229. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨229, by decide⟩
  hi := CT755Cell27.leafHi ⟨229, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨229, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5290

namespace L5298

/-- Leaf 5298 (`s56`, depth 6), cell 27 position 237. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨237, by decide⟩
  hi := CT755Cell27.leafHi ⟨237, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨237, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5298

namespace L5299

/-- Leaf 5299 (`s56`, depth 5), cell 27 position 238. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨238, by decide⟩
  hi := CT755Cell27.leafHi ⟨238, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨238, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5299

namespace L5308

/-- Leaf 5308 (`s56`, depth 6), cell 27 position 247. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨247, by decide⟩
  hi := CT755Cell27.leafHi ⟨247, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨247, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5308

namespace L5309

/-- Leaf 5309 (`s56`, depth 5), cell 27 position 248. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨248, by decide⟩
  hi := CT755Cell27.leafHi ⟨248, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨248, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5309

namespace L5314

/-- Leaf 5314 (`s56`, depth 6), cell 27 position 253. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨253, by decide⟩
  hi := CT755Cell27.leafHi ⟨253, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨253, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5314

namespace L5315

/-- Leaf 5315 (`s56`, depth 5), cell 27 position 254. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨254, by decide⟩
  hi := CT755Cell27.leafHi ⟨254, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨254, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5315

namespace L5320

/-- Leaf 5320 (`s56`, depth 6), cell 27 position 259. -/
def p : Ps56 where
  lo := CT755Cell27.leafLo ⟨259, by decide⟩
  hi := CT755Cell27.leafHi ⟨259, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨259, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5320

namespace L5322

/-- Leaf 5322 (`s56`, depth 11), cell 28 position 1. -/
def p : Ps56 where
  lo := CT755Cell28.leafLo ⟨1, by decide⟩
  hi := CT755Cell28.leafHi ⟨1, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨1, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5322

namespace L5324

/-- Leaf 5324 (`s56`, depth 12), cell 28 position 3. -/
def p : Ps56 where
  lo := CT755Cell28.leafLo ⟨3, by decide⟩
  hi := CT755Cell28.leafHi ⟨3, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨3, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5324

namespace L5326

/-- Leaf 5326 (`s56`, depth 11), cell 28 position 5. -/
def p : Ps56 where
  lo := CT755Cell28.leafLo ⟨5, by decide⟩
  hi := CT755Cell28.leafHi ⟨5, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨5, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5326

namespace L5328

/-- Leaf 5328 (`s56`, depth 12), cell 28 position 7. -/
def p : Ps56 where
  lo := CT755Cell28.leafLo ⟨7, by decide⟩
  hi := CT755Cell28.leafHi ⟨7, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨7, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5328

namespace L5330

/-- Leaf 5330 (`s56`, depth 11), cell 28 position 9. -/
def p : Ps56 where
  lo := CT755Cell28.leafLo ⟨9, by decide⟩
  hi := CT755Cell28.leafHi ⟨9, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨9, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5330

namespace L5332

/-- Leaf 5332 (`s56`, depth 12), cell 28 position 11. -/
def p : Ps56 where
  lo := CT755Cell28.leafLo ⟨11, by decide⟩
  hi := CT755Cell28.leafHi ⟨11, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨11, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5332

namespace L5336

/-- Leaf 5336 (`s56`, depth 11), cell 28 position 15. -/
def p : Ps56 where
  lo := CT755Cell28.leafLo ⟨15, by decide⟩
  hi := CT755Cell28.leafHi ⟨15, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨15, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5336

namespace L5338

/-- Leaf 5338 (`s56`, depth 12), cell 28 position 17. -/
def p : Ps56 where
  lo := CT755Cell28.leafLo ⟨17, by decide⟩
  hi := CT755Cell28.leafHi ⟨17, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨17, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5338

namespace L5395

/-- Leaf 5395 (`s56`, depth 11), cell 28 position 74. -/
def p : Ps56 where
  lo := CT755Cell28.leafLo ⟨74, by decide⟩
  hi := CT755Cell28.leafHi ⟨74, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨74, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5395

namespace L5451

/-- Leaf 5451 (`s56`, depth 11), cell 28 position 130. -/
def p : Ps56 where
  lo := CT755Cell28.leafLo ⟨130, by decide⟩
  hi := CT755Cell28.leafHi ⟨130, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell28.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨130, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5451

namespace L5663

/-- Leaf 5663 (`s56`, depth 7), cell 31 position 12. -/
def p : Ps56 where
  lo := CT755Cell31.leafLo ⟨12, by decide⟩
  hi := CT755Cell31.leafHi ⟨12, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell31.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell31.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell31.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell31.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell31.leafB ⟨12, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5663

namespace L5665

/-- Leaf 5665 (`s56`, depth 8), cell 31 position 14. -/
def p : Ps56 where
  lo := CT755Cell31.leafLo ⟨14, by decide⟩
  hi := CT755Cell31.leafHi ⟨14, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell31.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell31.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell31.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell31.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell31.leafB ⟨14, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5665

namespace L5666

/-- Leaf 5666 (`s56`, depth 7), cell 31 position 15. -/
def p : Ps56 where
  lo := CT755Cell31.leafLo ⟨15, by decide⟩
  hi := CT755Cell31.leafHi ⟨15, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell31.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell31.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell31.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell31.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell31.leafB ⟨15, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5666

namespace L5669

/-- Leaf 5669 (`s56`, depth 8), cell 31 position 18. -/
def p : Ps56 where
  lo := CT755Cell31.leafLo ⟨18, by decide⟩
  hi := CT755Cell31.leafHi ⟨18, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell31.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell31.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell31.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell31.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell31.leafB ⟨18, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5669

namespace L5762

/-- Leaf 5762 (`s56`, depth 7), cell 32 position 24. -/
def p : Ps56 where
  lo := CT755Cell32.leafLo ⟨24, by decide⟩
  hi := CT755Cell32.leafHi ⟨24, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨24, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5762

namespace L5765

/-- Leaf 5765 (`s56`, depth 8), cell 32 position 27. -/
def p : Ps56 where
  lo := CT755Cell32.leafLo ⟨27, by decide⟩
  hi := CT755Cell32.leafHi ⟨27, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨27, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5765

namespace L5766

/-- Leaf 5766 (`s56`, depth 7), cell 32 position 28. -/
def p : Ps56 where
  lo := CT755Cell32.leafLo ⟨28, by decide⟩
  hi := CT755Cell32.leafHi ⟨28, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨28, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5766

namespace L5770

/-- Leaf 5770 (`s56`, depth 8), cell 32 position 32. -/
def p : Ps56 where
  lo := CT755Cell32.leafLo ⟨32, by decide⟩
  hi := CT755Cell32.leafHi ⟨32, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨32, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5770

namespace L5771

/-- Leaf 5771 (`s56`, depth 7), cell 32 position 33. -/
def p : Ps56 where
  lo := CT755Cell32.leafLo ⟨33, by decide⟩
  hi := CT755Cell32.leafHi ⟨33, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨33, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5771

namespace L5773

/-- Leaf 5773 (`s56`, depth 7), cell 32 position 35. -/
def p : Ps56 where
  lo := CT755Cell32.leafLo ⟨35, by decide⟩
  hi := CT755Cell32.leafHi ⟨35, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨35, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5773

namespace L5775

/-- Leaf 5775 (`s56`, depth 8), cell 32 position 37. -/
def p : Ps56 where
  lo := CT755Cell32.leafLo ⟨37, by decide⟩
  hi := CT755Cell32.leafHi ⟨37, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨37, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5775

namespace L5777

/-- Leaf 5777 (`s56`, depth 7), cell 32 position 39. -/
def p : Ps56 where
  lo := CT755Cell32.leafLo ⟨39, by decide⟩
  hi := CT755Cell32.leafHi ⟨39, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨39, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5777

namespace L5780

/-- Leaf 5780 (`s56`, depth 7), cell 32 position 42. -/
def p : Ps56 where
  lo := CT755Cell32.leafLo ⟨42, by decide⟩
  hi := CT755Cell32.leafHi ⟨42, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨42, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5780

namespace L5782

/-- Leaf 5782 (`s56`, depth 7), cell 32 position 44. -/
def p : Ps56 where
  lo := CT755Cell32.leafLo ⟨44, by decide⟩
  hi := CT755Cell32.leafHi ⟨44, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨44, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5782

namespace L5784

/-- Leaf 5784 (`s56`, depth 8), cell 32 position 46. -/
def p : Ps56 where
  lo := CT755Cell32.leafLo ⟨46, by decide⟩
  hi := CT755Cell32.leafHi ⟨46, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell32.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨46, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5784

namespace L5898

/-- Leaf 5898 (`s56`, depth 9), cell 33 position 17. -/
def p : Ps56 where
  lo := CT755Cell33.leafLo ⟨17, by decide⟩
  hi := CT755Cell33.leafHi ⟨17, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨17, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5898

namespace L5900

/-- Leaf 5900 (`s56`, depth 9), cell 33 position 19. -/
def p : Ps56 where
  lo := CT755Cell33.leafLo ⟨19, by decide⟩
  hi := CT755Cell33.leafHi ⟨19, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨19, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5900

namespace L5902

/-- Leaf 5902 (`s56`, depth 9), cell 33 position 21. -/
def p : Ps56 where
  lo := CT755Cell33.leafLo ⟨21, by decide⟩
  hi := CT755Cell33.leafHi ⟨21, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨21, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5902

namespace L5904

/-- Leaf 5904 (`s56`, depth 9), cell 33 position 23. -/
def p : Ps56 where
  lo := CT755Cell33.leafLo ⟨23, by decide⟩
  hi := CT755Cell33.leafHi ⟨23, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨23, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5904

namespace L5906

/-- Leaf 5906 (`s56`, depth 9), cell 33 position 25. -/
def p : Ps56 where
  lo := CT755Cell33.leafLo ⟨25, by decide⟩
  hi := CT755Cell33.leafHi ⟨25, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨25, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5906

namespace L5908

/-- Leaf 5908 (`s56`, depth 9), cell 33 position 27. -/
def p : Ps56 where
  lo := CT755Cell33.leafLo ⟨27, by decide⟩
  hi := CT755Cell33.leafHi ⟨27, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨27, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5908

namespace L5973

/-- Leaf 5973 (`s56`, depth 9), cell 33 position 92. -/
def p : Ps56 where
  lo := CT755Cell33.leafLo ⟨92, by decide⟩
  hi := CT755Cell33.leafHi ⟨92, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨92, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5973

namespace L5975

/-- Leaf 5975 (`s56`, depth 9), cell 33 position 94. -/
def p : Ps56 where
  lo := CT755Cell33.leafLo ⟨94, by decide⟩
  hi := CT755Cell33.leafHi ⟨94, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨94, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5975

namespace L5977

/-- Leaf 5977 (`s56`, depth 9), cell 33 position 96. -/
def p : Ps56 where
  lo := CT755Cell33.leafLo ⟨96, by decide⟩
  hi := CT755Cell33.leafHi ⟨96, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨96, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5977

namespace L5979

/-- Leaf 5979 (`s56`, depth 10), cell 33 position 98. -/
def p : Ps56 where
  lo := CT755Cell33.leafLo ⟨98, by decide⟩
  hi := CT755Cell33.leafHi ⟨98, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨98, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5979

namespace L5980

/-- Leaf 5980 (`s56`, depth 9), cell 33 position 99. -/
def p : Ps56 where
  lo := CT755Cell33.leafLo ⟨99, by decide⟩
  hi := CT755Cell33.leafHi ⟨99, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨99, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5980

namespace L5982

/-- Leaf 5982 (`s56`, depth 10), cell 33 position 101. -/
def p : Ps56 where
  lo := CT755Cell33.leafLo ⟨101, by decide⟩
  hi := CT755Cell33.leafHi ⟨101, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨101, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5982

namespace L5983

/-- Leaf 5983 (`s56`, depth 9), cell 33 position 102. -/
def p : Ps56 where
  lo := CT755Cell33.leafLo ⟨102, by decide⟩
  hi := CT755Cell33.leafHi ⟨102, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨102, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5983

namespace L5985

/-- Leaf 5985 (`s56`, depth 9), cell 33 position 104. -/
def p : Ps56 where
  lo := CT755Cell33.leafLo ⟨104, by decide⟩
  hi := CT755Cell33.leafHi ⟨104, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨104, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5985

namespace L5988

/-- Leaf 5988 (`s56`, depth 9), cell 33 position 107. -/
def p : Ps56 where
  lo := CT755Cell33.leafLo ⟨107, by decide⟩
  hi := CT755Cell33.leafHi ⟨107, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨107, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5988

namespace L5990

/-- Leaf 5990 (`s56`, depth 9), cell 33 position 109. -/
def p : Ps56 where
  lo := CT755Cell33.leafLo ⟨109, by decide⟩
  hi := CT755Cell33.leafHi ⟨109, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨109, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5990

namespace L5992

/-- Leaf 5992 (`s56`, depth 10), cell 33 position 111. -/
def p : Ps56 where
  lo := CT755Cell33.leafLo ⟨111, by decide⟩
  hi := CT755Cell33.leafHi ⟨111, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell33.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨111, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L5992

namespace L6115

/-- Leaf 6115 (`s56`, depth 8), cell 34 position 20. -/
def p : Ps56 where
  lo := CT755Cell34.leafLo ⟨20, by decide⟩
  hi := CT755Cell34.leafHi ⟨20, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨20, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6115

namespace L6117

/-- Leaf 6117 (`s56`, depth 9), cell 34 position 22. -/
def p : Ps56 where
  lo := CT755Cell34.leafLo ⟨22, by decide⟩
  hi := CT755Cell34.leafHi ⟨22, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨22, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6117

namespace L6118

/-- Leaf 6118 (`s56`, depth 8), cell 34 position 23. -/
def p : Ps56 where
  lo := CT755Cell34.leafLo ⟨23, by decide⟩
  hi := CT755Cell34.leafHi ⟨23, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨23, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6118

namespace L6120

/-- Leaf 6120 (`s56`, depth 9), cell 34 position 25. -/
def p : Ps56 where
  lo := CT755Cell34.leafLo ⟨25, by decide⟩
  hi := CT755Cell34.leafHi ⟨25, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨25, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6120

namespace L6123

/-- Leaf 6123 (`s56`, depth 8), cell 34 position 28. -/
def p : Ps56 where
  lo := CT755Cell34.leafLo ⟨28, by decide⟩
  hi := CT755Cell34.leafHi ⟨28, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨28, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6123

namespace L6125

/-- Leaf 6125 (`s56`, depth 8), cell 34 position 30. -/
def p : Ps56 where
  lo := CT755Cell34.leafLo ⟨30, by decide⟩
  hi := CT755Cell34.leafHi ⟨30, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨30, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6125

namespace L6127

/-- Leaf 6127 (`s56`, depth 9), cell 34 position 32. -/
def p : Ps56 where
  lo := CT755Cell34.leafLo ⟨32, by decide⟩
  hi := CT755Cell34.leafHi ⟨32, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨32, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6127

namespace L6212

/-- Leaf 6212 (`s56`, depth 8), cell 34 position 117. -/
def p : Ps56 where
  lo := CT755Cell34.leafLo ⟨117, by decide⟩
  hi := CT755Cell34.leafHi ⟨117, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨117, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6212

namespace L6214

/-- Leaf 6214 (`s56`, depth 9), cell 34 position 119. -/
def p : Ps56 where
  lo := CT755Cell34.leafLo ⟨119, by decide⟩
  hi := CT755Cell34.leafHi ⟨119, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨119, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6214

namespace L6215

/-- Leaf 6215 (`s56`, depth 8), cell 34 position 120. -/
def p : Ps56 where
  lo := CT755Cell34.leafLo ⟨120, by decide⟩
  hi := CT755Cell34.leafHi ⟨120, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨120, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6215

namespace L6217

/-- Leaf 6217 (`s56`, depth 9), cell 34 position 122. -/
def p : Ps56 where
  lo := CT755Cell34.leafLo ⟨122, by decide⟩
  hi := CT755Cell34.leafHi ⟨122, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨122, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6217

namespace L6220

/-- Leaf 6220 (`s56`, depth 8), cell 34 position 125. -/
def p : Ps56 where
  lo := CT755Cell34.leafLo ⟨125, by decide⟩
  hi := CT755Cell34.leafHi ⟨125, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨125, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6220

namespace L6222

/-- Leaf 6222 (`s56`, depth 9), cell 34 position 127. -/
def p : Ps56 where
  lo := CT755Cell34.leafLo ⟨127, by decide⟩
  hi := CT755Cell34.leafHi ⟨127, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨127, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6222

namespace L6223

/-- Leaf 6223 (`s56`, depth 8), cell 34 position 128. -/
def p : Ps56 where
  lo := CT755Cell34.leafLo ⟨128, by decide⟩
  hi := CT755Cell34.leafHi ⟨128, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨128, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6223

namespace L6225

/-- Leaf 6225 (`s56`, depth 9), cell 34 position 130. -/
def p : Ps56 where
  lo := CT755Cell34.leafLo ⟨130, by decide⟩
  hi := CT755Cell34.leafHi ⟨130, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell34.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨130, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6225

namespace L6370

/-- Leaf 6370 (`s56`, depth 7), cell 35 position 75. -/
def p : Ps56 where
  lo := CT755Cell35.leafLo ⟨75, by decide⟩
  hi := CT755Cell35.leafHi ⟨75, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨75, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6370

namespace L6372

/-- Leaf 6372 (`s56`, depth 7), cell 35 position 77. -/
def p : Ps56 where
  lo := CT755Cell35.leafLo ⟨77, by decide⟩
  hi := CT755Cell35.leafHi ⟨77, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨77, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6372

namespace L6374

/-- Leaf 6374 (`s56`, depth 7), cell 35 position 79. -/
def p : Ps56 where
  lo := CT755Cell35.leafLo ⟨79, by decide⟩
  hi := CT755Cell35.leafHi ⟨79, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨79, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6374

namespace L6377

/-- Leaf 6377 (`s56`, depth 8), cell 35 position 82. -/
def p : Ps56 where
  lo := CT755Cell35.leafLo ⟨82, by decide⟩
  hi := CT755Cell35.leafHi ⟨82, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨82, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6377

namespace L6378

/-- Leaf 6378 (`s56`, depth 7), cell 35 position 83. -/
def p : Ps56 where
  lo := CT755Cell35.leafLo ⟨83, by decide⟩
  hi := CT755Cell35.leafHi ⟨83, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨83, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6378

namespace L6381

/-- Leaf 6381 (`s56`, depth 8), cell 35 position 86. -/
def p : Ps56 where
  lo := CT755Cell35.leafLo ⟨86, by decide⟩
  hi := CT755Cell35.leafHi ⟨86, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨86, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6381

namespace L6382

/-- Leaf 6382 (`s56`, depth 7), cell 35 position 87. -/
def p : Ps56 where
  lo := CT755Cell35.leafLo ⟨87, by decide⟩
  hi := CT755Cell35.leafHi ⟨87, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨87, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6382

namespace L6385

/-- Leaf 6385 (`s56`, depth 8), cell 35 position 90. -/
def p : Ps56 where
  lo := CT755Cell35.leafLo ⟨90, by decide⟩
  hi := CT755Cell35.leafHi ⟨90, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨90, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6385

namespace L6386

/-- Leaf 6386 (`s56`, depth 7), cell 35 position 91. -/
def p : Ps56 where
  lo := CT755Cell35.leafLo ⟨91, by decide⟩
  hi := CT755Cell35.leafHi ⟨91, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨91, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6386

namespace L6390

/-- Leaf 6390 (`s56`, depth 8), cell 35 position 95. -/
def p : Ps56 where
  lo := CT755Cell35.leafLo ⟨95, by decide⟩
  hi := CT755Cell35.leafHi ⟨95, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨95, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6390

namespace L6391

/-- Leaf 6391 (`s56`, depth 7), cell 35 position 96. -/
def p : Ps56 where
  lo := CT755Cell35.leafLo ⟨96, by decide⟩
  hi := CT755Cell35.leafHi ⟨96, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨96, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6391

namespace L6394

/-- Leaf 6394 (`s56`, depth 8), cell 35 position 99. -/
def p : Ps56 where
  lo := CT755Cell35.leafLo ⟨99, by decide⟩
  hi := CT755Cell35.leafHi ⟨99, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨99, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6394

namespace L6395

/-- Leaf 6395 (`s56`, depth 7), cell 35 position 100. -/
def p : Ps56 where
  lo := CT755Cell35.leafLo ⟨100, by decide⟩
  hi := CT755Cell35.leafHi ⟨100, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨100, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6395

namespace L6398

/-- Leaf 6398 (`s56`, depth 8), cell 35 position 103. -/
def p : Ps56 where
  lo := CT755Cell35.leafLo ⟨103, by decide⟩
  hi := CT755Cell35.leafHi ⟨103, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨103, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6398

namespace L6399

/-- Leaf 6399 (`s56`, depth 7), cell 35 position 104. -/
def p : Ps56 where
  lo := CT755Cell35.leafLo ⟨104, by decide⟩
  hi := CT755Cell35.leafHi ⟨104, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨104, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6399

namespace L6402

/-- Leaf 6402 (`s56`, depth 8), cell 35 position 107. -/
def p : Ps56 where
  lo := CT755Cell35.leafLo ⟨107, by decide⟩
  hi := CT755Cell35.leafHi ⟨107, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨107, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6402

namespace L6403

/-- Leaf 6403 (`s56`, depth 7), cell 35 position 108. -/
def p : Ps56 where
  lo := CT755Cell35.leafLo ⟨108, by decide⟩
  hi := CT755Cell35.leafHi ⟨108, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨108, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6403

namespace L6406

/-- Leaf 6406 (`s56`, depth 8), cell 35 position 111. -/
def p : Ps56 where
  lo := CT755Cell35.leafLo ⟨111, by decide⟩
  hi := CT755Cell35.leafHi ⟨111, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell35.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨111, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6406

namespace L6613

/-- Leaf 6613 (`s56`, depth 7), cell 36 position 102. -/
def p : Ps56 where
  lo := CT755Cell36.leafLo ⟨102, by decide⟩
  hi := CT755Cell36.leafHi ⟨102, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨102, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6613

namespace L6615

/-- Leaf 6615 (`s56`, depth 7), cell 36 position 104. -/
def p : Ps56 where
  lo := CT755Cell36.leafLo ⟨104, by decide⟩
  hi := CT755Cell36.leafHi ⟨104, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨104, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6615

namespace L6617

/-- Leaf 6617 (`s56`, depth 7), cell 36 position 106. -/
def p : Ps56 where
  lo := CT755Cell36.leafLo ⟨106, by decide⟩
  hi := CT755Cell36.leafHi ⟨106, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨106, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6617

namespace L6620

/-- Leaf 6620 (`s56`, depth 8), cell 36 position 109. -/
def p : Ps56 where
  lo := CT755Cell36.leafLo ⟨109, by decide⟩
  hi := CT755Cell36.leafHi ⟨109, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨109, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6620

namespace L6621

/-- Leaf 6621 (`s56`, depth 7), cell 36 position 110. -/
def p : Ps56 where
  lo := CT755Cell36.leafLo ⟨110, by decide⟩
  hi := CT755Cell36.leafHi ⟨110, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨110, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6621

namespace L6624

/-- Leaf 6624 (`s56`, depth 8), cell 36 position 113. -/
def p : Ps56 where
  lo := CT755Cell36.leafLo ⟨113, by decide⟩
  hi := CT755Cell36.leafHi ⟨113, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨113, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6624

namespace L6625

/-- Leaf 6625 (`s56`, depth 7), cell 36 position 114. -/
def p : Ps56 where
  lo := CT755Cell36.leafLo ⟨114, by decide⟩
  hi := CT755Cell36.leafHi ⟨114, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨114, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6625

namespace L6629

/-- Leaf 6629 (`s56`, depth 8), cell 36 position 118. -/
def p : Ps56 where
  lo := CT755Cell36.leafLo ⟨118, by decide⟩
  hi := CT755Cell36.leafHi ⟨118, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨118, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6629

namespace L6630

/-- Leaf 6630 (`s56`, depth 7), cell 36 position 119. -/
def p : Ps56 where
  lo := CT755Cell36.leafLo ⟨119, by decide⟩
  hi := CT755Cell36.leafHi ⟨119, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨119, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6630

namespace L6634

/-- Leaf 6634 (`s56`, depth 8), cell 36 position 123. -/
def p : Ps56 where
  lo := CT755Cell36.leafLo ⟨123, by decide⟩
  hi := CT755Cell36.leafHi ⟨123, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨123, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6634

namespace L6635

/-- Leaf 6635 (`s56`, depth 7), cell 36 position 124. -/
def p : Ps56 where
  lo := CT755Cell36.leafLo ⟨124, by decide⟩
  hi := CT755Cell36.leafHi ⟨124, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨124, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6635

namespace L6638

/-- Leaf 6638 (`s56`, depth 8), cell 36 position 127. -/
def p : Ps56 where
  lo := CT755Cell36.leafLo ⟨127, by decide⟩
  hi := CT755Cell36.leafHi ⟨127, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨127, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6638

namespace L6639

/-- Leaf 6639 (`s56`, depth 7), cell 36 position 128. -/
def p : Ps56 where
  lo := CT755Cell36.leafLo ⟨128, by decide⟩
  hi := CT755Cell36.leafHi ⟨128, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨128, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6639

namespace L6642

/-- Leaf 6642 (`s56`, depth 8), cell 36 position 131. -/
def p : Ps56 where
  lo := CT755Cell36.leafLo ⟨131, by decide⟩
  hi := CT755Cell36.leafHi ⟨131, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨131, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6642

namespace L6643

/-- Leaf 6643 (`s56`, depth 7), cell 36 position 132. -/
def p : Ps56 where
  lo := CT755Cell36.leafLo ⟨132, by decide⟩
  hi := CT755Cell36.leafHi ⟨132, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨132, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6643

namespace L6646

/-- Leaf 6646 (`s56`, depth 8), cell 36 position 135. -/
def p : Ps56 where
  lo := CT755Cell36.leafLo ⟨135, by decide⟩
  hi := CT755Cell36.leafHi ⟨135, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨135, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6646

namespace L6647

/-- Leaf 6647 (`s56`, depth 7), cell 36 position 136. -/
def p : Ps56 where
  lo := CT755Cell36.leafLo ⟨136, by decide⟩
  hi := CT755Cell36.leafHi ⟨136, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨136, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6647

namespace L6650

/-- Leaf 6650 (`s56`, depth 8), cell 36 position 139. -/
def p : Ps56 where
  lo := CT755Cell36.leafLo ⟨139, by decide⟩
  hi := CT755Cell36.leafHi ⟨139, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨139, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6650

namespace L6651

/-- Leaf 6651 (`s56`, depth 7), cell 36 position 140. -/
def p : Ps56 where
  lo := CT755Cell36.leafLo ⟨140, by decide⟩
  hi := CT755Cell36.leafHi ⟨140, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨140, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6651

namespace L6653

/-- Leaf 6653 (`s56`, depth 7), cell 36 position 142. -/
def p : Ps56 where
  lo := CT755Cell36.leafLo ⟨142, by decide⟩
  hi := CT755Cell36.leafHi ⟨142, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell36.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨142, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L6653

namespace L7657

/-- Leaf 7657 (`s56`, depth 4), cell 44 position 0. -/
def p : Ps56 where
  lo := CT755Cell44.leafLo ⟨0, by decide⟩
  hi := CT755Cell44.leafHi ⟨0, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell44.leafB ⟨0, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7657

namespace L7659

/-- Leaf 7659 (`s56`, depth 10), cell 44 position 2. -/
def p : Ps56 where
  lo := CT755Cell44.leafLo ⟨2, by decide⟩
  hi := CT755Cell44.leafHi ⟨2, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell44.leafB ⟨2, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7659

namespace L7668

/-- Leaf 7668 (`s56`, depth 5), cell 44 position 11. -/
def p : Ps56 where
  lo := CT755Cell44.leafLo ⟨11, by decide⟩
  hi := CT755Cell44.leafHi ⟨11, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell44.leafB ⟨11, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7668

namespace L7669

/-- Leaf 7669 (`s56`, depth 4), cell 44 position 12. -/
def p : Ps56 where
  lo := CT755Cell44.leafLo ⟨12, by decide⟩
  hi := CT755Cell44.leafHi ⟨12, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell44.leafB ⟨12, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7669

namespace L7670

/-- Leaf 7670 (`s56`, depth 10), cell 44 position 13. -/
def p : Ps56 where
  lo := CT755Cell44.leafLo ⟨13, by decide⟩
  hi := CT755Cell44.leafHi ⟨13, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell44.leafB ⟨13, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7670

namespace L7672

/-- Leaf 7672 (`s56`, depth 11), cell 44 position 15. -/
def p : Ps56 where
  lo := CT755Cell44.leafLo ⟨15, by decide⟩
  hi := CT755Cell44.leafHi ⟨15, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell44.leafB ⟨15, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7672

namespace L7673

/-- Leaf 7673 (`s56`, depth 10), cell 44 position 16. -/
def p : Ps56 where
  lo := CT755Cell44.leafLo ⟨16, by decide⟩
  hi := CT755Cell44.leafHi ⟨16, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell44.leafB ⟨16, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7673

namespace L7675

/-- Leaf 7675 (`s56`, depth 11), cell 44 position 18. -/
def p : Ps56 where
  lo := CT755Cell44.leafLo ⟨18, by decide⟩
  hi := CT755Cell44.leafHi ⟨18, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell44.leafB ⟨18, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7675

namespace L7683

/-- Leaf 7683 (`s56`, depth 5), cell 44 position 26. -/
def p : Ps56 where
  lo := CT755Cell44.leafLo ⟨26, by decide⟩
  hi := CT755Cell44.leafHi ⟨26, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell44.leafB ⟨26, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7683

namespace L7684

/-- Leaf 7684 (`s56`, depth 4), cell 44 position 27. -/
def p : Ps56 where
  lo := CT755Cell44.leafLo ⟨27, by decide⟩
  hi := CT755Cell44.leafHi ⟨27, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell44.leafB ⟨27, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7684

namespace L7690

/-- Leaf 7690 (`s56`, depth 5), cell 44 position 33. -/
def p : Ps56 where
  lo := CT755Cell44.leafLo ⟨33, by decide⟩
  hi := CT755Cell44.leafHi ⟨33, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell44.leafB ⟨33, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7690

namespace L7691

/-- Leaf 7691 (`s56`, depth 4), cell 44 position 34. -/
def p : Ps56 where
  lo := CT755Cell44.leafLo ⟨34, by decide⟩
  hi := CT755Cell44.leafHi ⟨34, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell44.leafB ⟨34, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7691

namespace L7697

/-- Leaf 7697 (`s56`, depth 5), cell 44 position 40. -/
def p : Ps56 where
  lo := CT755Cell44.leafLo ⟨40, by decide⟩
  hi := CT755Cell44.leafHi ⟨40, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell44.leafB ⟨40, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7697

namespace L7698

/-- Leaf 7698 (`s56`, depth 4), cell 44 position 41. -/
def p : Ps56 where
  lo := CT755Cell44.leafLo ⟨41, by decide⟩
  hi := CT755Cell44.leafHi ⟨41, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell44.leafB ⟨41, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7698

namespace L7704

/-- Leaf 7704 (`s56`, depth 5), cell 44 position 47. -/
def p : Ps56 where
  lo := CT755Cell44.leafLo ⟨47, by decide⟩
  hi := CT755Cell44.leafHi ⟨47, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell44.leafB ⟨47, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7704

namespace L7705

/-- Leaf 7705 (`s56`, depth 4), cell 44 position 48. -/
def p : Ps56 where
  lo := CT755Cell44.leafLo ⟨48, by decide⟩
  hi := CT755Cell44.leafHi ⟨48, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell44.leafB ⟨48, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7705

namespace L7711

/-- Leaf 7711 (`s56`, depth 5), cell 44 position 54. -/
def p : Ps56 where
  lo := CT755Cell44.leafLo ⟨54, by decide⟩
  hi := CT755Cell44.leafHi ⟨54, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell44.leafB ⟨54, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7711

namespace L7712

/-- Leaf 7712 (`s56`, depth 4), cell 44 position 55. -/
def p : Ps56 where
  lo := CT755Cell44.leafLo ⟨55, by decide⟩
  hi := CT755Cell44.leafHi ⟨55, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell44.leafB ⟨55, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7712

namespace L7716

/-- Leaf 7716 (`s56`, depth 5), cell 44 position 59. -/
def p : Ps56 where
  lo := CT755Cell44.leafLo ⟨59, by decide⟩
  hi := CT755Cell44.leafHi ⟨59, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell44.leafB ⟨59, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7716

namespace L7717

/-- Leaf 7717 (`s56`, depth 4), cell 44 position 60. -/
def p : Ps56 where
  lo := CT755Cell44.leafLo ⟨60, by decide⟩
  hi := CT755Cell44.leafHi ⟨60, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell44.leafB ⟨60, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7717

namespace L7721

/-- Leaf 7721 (`s56`, depth 5), cell 44 position 64. -/
def p : Ps56 where
  lo := CT755Cell44.leafLo ⟨64, by decide⟩
  hi := CT755Cell44.leafHi ⟨64, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell44.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell44.leafB ⟨64, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7721

namespace L7722

/-- Leaf 7722 (`s56`, depth 4), cell 45 position 0. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨0, by decide⟩
  hi := CT755Cell45.leafHi ⟨0, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨0, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7722

namespace L7723

/-- Leaf 7723 (`s56`, depth 10), cell 45 position 1. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨1, by decide⟩
  hi := CT755Cell45.leafHi ⟨1, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨1, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7723

namespace L7727

/-- Leaf 7727 (`s56`, depth 11), cell 45 position 5. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨5, by decide⟩
  hi := CT755Cell45.leafHi ⟨5, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨5, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7727

namespace L7728

/-- Leaf 7728 (`s56`, depth 10), cell 45 position 6. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨6, by decide⟩
  hi := CT755Cell45.leafHi ⟨6, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨6, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7728

namespace L7732

/-- Leaf 7732 (`s56`, depth 11), cell 45 position 10. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨10, by decide⟩
  hi := CT755Cell45.leafHi ⟨10, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨10, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7732

namespace L7733

/-- Leaf 7733 (`s56`, depth 10), cell 45 position 11. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨11, by decide⟩
  hi := CT755Cell45.leafHi ⟨11, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨11, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7733

namespace L7736

/-- Leaf 7736 (`s56`, depth 11), cell 45 position 14. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨14, by decide⟩
  hi := CT755Cell45.leafHi ⟨14, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨14, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7736

namespace L7737

/-- Leaf 7737 (`s56`, depth 10), cell 45 position 15. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨15, by decide⟩
  hi := CT755Cell45.leafHi ⟨15, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨15, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7737

namespace L7740

/-- Leaf 7740 (`s56`, depth 11), cell 45 position 18. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨18, by decide⟩
  hi := CT755Cell45.leafHi ⟨18, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨18, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7740

namespace L7741

/-- Leaf 7741 (`s56`, depth 10), cell 45 position 19. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨19, by decide⟩
  hi := CT755Cell45.leafHi ⟨19, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨19, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7741

namespace L7744

/-- Leaf 7744 (`s56`, depth 11), cell 45 position 22. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨22, by decide⟩
  hi := CT755Cell45.leafHi ⟨22, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨22, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7744

namespace L7745

/-- Leaf 7745 (`s56`, depth 10), cell 45 position 23. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨23, by decide⟩
  hi := CT755Cell45.leafHi ⟨23, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨23, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7745

namespace L7748

/-- Leaf 7748 (`s56`, depth 11), cell 45 position 26. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨26, by decide⟩
  hi := CT755Cell45.leafHi ⟨26, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨26, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7748

namespace L7749

/-- Leaf 7749 (`s56`, depth 10), cell 45 position 27. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨27, by decide⟩
  hi := CT755Cell45.leafHi ⟨27, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨27, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7749

namespace L7751

/-- Leaf 7751 (`s56`, depth 10), cell 45 position 29. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨29, by decide⟩
  hi := CT755Cell45.leafHi ⟨29, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨29, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7751

namespace L7753

/-- Leaf 7753 (`s56`, depth 10), cell 45 position 31. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨31, by decide⟩
  hi := CT755Cell45.leafHi ⟨31, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨31, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7753

namespace L7756

/-- Leaf 7756 (`s56`, depth 11), cell 45 position 34. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨34, by decide⟩
  hi := CT755Cell45.leafHi ⟨34, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨34, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7756

namespace L7757

/-- Leaf 7757 (`s56`, depth 10), cell 45 position 35. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨35, by decide⟩
  hi := CT755Cell45.leafHi ⟨35, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨35, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7757

namespace L7760

/-- Leaf 7760 (`s56`, depth 11), cell 45 position 38. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨38, by decide⟩
  hi := CT755Cell45.leafHi ⟨38, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨38, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7760

namespace L7762

/-- Leaf 7762 (`s56`, depth 10), cell 45 position 40. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨40, by decide⟩
  hi := CT755Cell45.leafHi ⟨40, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨40, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7762

namespace L7767

/-- Leaf 7767 (`s56`, depth 5), cell 45 position 45. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨45, by decide⟩
  hi := CT755Cell45.leafHi ⟨45, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨45, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7767

namespace L7768

/-- Leaf 7768 (`s56`, depth 4), cell 45 position 46. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨46, by decide⟩
  hi := CT755Cell45.leafHi ⟨46, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨46, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7768

namespace L7769

/-- Leaf 7769 (`s56`, depth 10), cell 45 position 47. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨47, by decide⟩
  hi := CT755Cell45.leafHi ⟨47, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨47, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7769

namespace L7773

/-- Leaf 7773 (`s56`, depth 11), cell 45 position 51. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨51, by decide⟩
  hi := CT755Cell45.leafHi ⟨51, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨51, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7773

namespace L7774

/-- Leaf 7774 (`s56`, depth 10), cell 45 position 52. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨52, by decide⟩
  hi := CT755Cell45.leafHi ⟨52, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨52, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7774

namespace L7778

/-- Leaf 7778 (`s56`, depth 11), cell 45 position 56. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨56, by decide⟩
  hi := CT755Cell45.leafHi ⟨56, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨56, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7778

end

end P2Ls56B4
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
