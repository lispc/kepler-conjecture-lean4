/-
L755Cell19 — lane `t11-222-land-w1` (2026-12-06).

**The 31 main leaves of cell 19**, each a parameterized certificate (84 `QR` of
leaf data) closed through the Route-C bridge (`hpacked` packed decision +
`checkNLI6_of_packed755`), then dispatched through the 407-node AlignP template.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.CT755Cell19
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.T755Main
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.SB755

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755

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

namespace Leaf0

/-- Leaf 3544 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨0, by decide⟩
  hi := CT755Cell19.leafHi ⟨0, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(1227634328177 : Int), 9999999999⟩, ⟨(122763432817701 : Int), 999999999999⟩⟩, ⟨⟨(50773899423721 : Int), 499999999999⟩, ⟨(1408181999019 : Int), 9999999999⟩⟩),
    (⟨⟨(1227634328177 : Int), 9999999999⟩, ⟨(122763432817701 : Int), 999999999999⟩⟩, ⟨⟨(50773899423721 : Int), 499999999999⟩, ⟨(1408181999019 : Int), 9999999999⟩⟩),
    (⟨⟨(126017783348757 : Int), 999999999999⟩, ⟨(63008891674379 : Int), 499999999999⟩⟩, ⟨⟨(99902799779627 : Int), 999999999999⟩, ⟨(147581821497299 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12522636947831 : Int), 999999999999⟩, ⟨(1565329618479 : Int), 124999999999⟩⟩, ⟨⟨(5438215079633 : Int), 499999999999⟩, ⟨(3494067644281 : Int), 249999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2441050678789 : Int), 199999999999⟩, ⟨(6102626696973 : Int), 499999999999⟩⟩, ⟨⟨(5439769160223 : Int), 499999999999⟩, ⟨(20938203507 : Int), 1562499999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12522636947831 : Int), 999999999999⟩, ⟨(1565329618479 : Int), 124999999999⟩⟩, ⟨⟨(5438215079633 : Int), 499999999999⟩, ⟨(3494067644281 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨0, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf0

namespace Leaf1

/-- Leaf 3545 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨1, by decide⟩
  hi := CT755Cell19.leafHi ⟨1, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(128801709169627 : Int), 999999999999⟩, ⟨(32200427292407 : Int), 249999999999⟩⟩, ⟨⟨(26926540916351 : Int), 249999999999⟩, ⟨(5875936402449 : Int), 39999999999⟩⟩),
    (⟨⟨(1058941919757 : Int), 7812499999⟩, ⟨(135544565728897 : Int), 999999999999⟩⟩, ⟨⟨(113903723246971 : Int), 999999999999⟩, ⟨(38544293050129 : Int), 249999999999⟩⟩),
    (⟨⟨(33054032272767 : Int), 249999999999⟩, ⟨(132216129091069 : Int), 999999999999⟩⟩, ⟨⟨(106087386719193 : Int), 999999999999⟩, ⟨(153972971533139 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(3272052322329 : Int), 249999999999⟩, ⟨(13088209289317 : Int), 999999999999⟩⟩, ⟨⟨(5827842783539 : Int), 499999999999⟩, ⟨(7189357390673 : Int), 499999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(1280523776913 : Int), 99999999999⟩, ⟨(12805237769131 : Int), 999999999999⟩⟩, ⟨⟨(11658585981809 : Int), 999999999999⟩, ⟨(2771466049243 : Int), 199999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12522636947831 : Int), 999999999999⟩, ⟨(1565329618479 : Int), 124999999999⟩⟩, ⟨⟨(5438215079633 : Int), 499999999999⟩, ⟨(3494067644281 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨1, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf1

namespace Leaf2

/-- Leaf 3546 (`main`, depth 4): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨2, by decide⟩
  hi := CT755Cell19.leafHi ⟨2, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(2777233738403 : Int), 19999999999⟩, ⟨(138861686920151 : Int), 999999999999⟩⟩, ⟨⟨(55998886965361 : Int), 499999999999⟩, ⟨(32262445550939 : Int), 199999999999⟩⟩),
    (⟨⟨(135451794949563 : Int), 999999999999⟩, ⟨(33862948737391 : Int), 249999999999⟩⟩, ⟨⟨(103492656787879 : Int), 999999999999⟩, ⟨(10074652502751 : Int), 62499999999⟩⟩),
    (⟨⟨(135451794949563 : Int), 999999999999⟩, ⟨(33862948737391 : Int), 249999999999⟩⟩, ⟨⟨(103492656787879 : Int), 999999999999⟩, ⟨(10074652502751 : Int), 62499999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(200344005313 : Int), 15624999999⟩, ⟨(12822016340033 : Int), 999999999999⟩⟩, ⟨⟨(10870211170721 : Int), 999999999999⟩, ⟨(7256836692941 : Int), 499999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(3272052322329 : Int), 249999999999⟩, ⟨(13088209289317 : Int), 999999999999⟩⟩, ⟨⟨(5827842783539 : Int), 499999999999⟩, ⟨(7189357390673 : Int), 499999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(3272052322329 : Int), 249999999999⟩, ⟨(13088209289317 : Int), 999999999999⟩⟩, ⟨⟨(5827842783539 : Int), 499999999999⟩, ⟨(7189357390673 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨2, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf2

namespace Leaf3

/-- Leaf 3547 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨3, by decide⟩
  hi := CT755Cell19.leafHi ⟨3, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(122379730443981 : Int), 999999999999⟩, ⟨(61189865221991 : Int), 499999999999⟩⟩, ⟨⟨(5000813561099 : Int), 49999999999⟩, ⟨(8827855048513 : Int), 62499999999⟩⟩),
    (⟨⟨(122379730443981 : Int), 999999999999⟩, ⟨(61189865221991 : Int), 499999999999⟩⟩, ⟨⟨(5000813561099 : Int), 49999999999⟩, ⟨(8827855048513 : Int), 62499999999⟩⟩),
    (⟨⟨(62811954681449 : Int), 499999999999⟩, ⟨(125623909362899 : Int), 999999999999⟩⟩, ⟨⟨(98232489015283 : Int), 999999999999⟩, ⟨(29606155649863 : Int), 199999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12522636947831 : Int), 999999999999⟩, ⟨(1565329618479 : Int), 124999999999⟩⟩, ⟨⟨(5438215079633 : Int), 499999999999⟩, ⟨(3494067644281 : Int), 249999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(11071460630571 : Int), 999999999999⟩, ⟨(2767865157643 : Int), 249999999999⟩⟩, ⟨⟨(1174507136323 : Int), 124999999999⟩, ⟨(6262359621961 : Int), 499999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12522636947831 : Int), 999999999999⟩, ⟨(1565329618479 : Int), 124999999999⟩⟩, ⟨⟨(5438215079633 : Int), 499999999999⟩, ⟨(3494067644281 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨3, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf3

namespace Leaf4

/-- Leaf 3548 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨4, by decide⟩
  hi := CT755Cell19.leafHi ⟨4, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(1031030041431 : Int), 7999999999⟩, ⟨(32219688794719 : Int), 249999999999⟩⟩, ⟨⟨(13403702467703 : Int), 124999999999⟩, ⟨(147381395443861 : Int), 999999999999⟩⟩),
    (⟨⟨(6781282257441 : Int), 49999999999⟩, ⟨(135625645148821 : Int), 999999999999⟩⟩, ⟨⟨(2268033265087 : Int), 19999999999⟩, ⟨(38672255894257 : Int), 249999999999⟩⟩),
    (⟨⟨(26459043504439 : Int), 199999999999⟩, ⟨(33073804380549 : Int), 249999999999⟩⟩, ⟨⟨(105576353193427 : Int), 999999999999⟩, ⟨(154459324111129 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(3272052322329 : Int), 249999999999⟩, ⟨(13088209289317 : Int), 999999999999⟩⟩, ⟨⟨(5827842783539 : Int), 499999999999⟩, ⟨(7189357390673 : Int), 499999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(11779143227171 : Int), 999999999999⟩, ⟨(2944785806793 : Int), 249999999999⟩⟩, ⟨⟨(1035106152771 : Int), 99999999999⟩, ⟨(13051894712341 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12522636947831 : Int), 999999999999⟩, ⟨(1565329618479 : Int), 124999999999⟩⟩, ⟨⟨(5438215079633 : Int), 499999999999⟩, ⟨(3494067644281 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨4, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf4

namespace Leaf5

/-- Leaf 3549 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨5, by decide⟩
  hi := CT755Cell19.leafHi ⟨5, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(6781282257441 : Int), 49999999999⟩, ⟨(135625645148821 : Int), 999999999999⟩⟩, ⟨⟨(2268033265087 : Int), 19999999999⟩, ⟨(38672255894257 : Int), 249999999999⟩⟩),
    (⟨⟨(1031030041431 : Int), 7999999999⟩, ⟨(32219688794719 : Int), 249999999999⟩⟩, ⟨⟨(13403702467703 : Int), 124999999999⟩, ⟨(147381395443861 : Int), 999999999999⟩⟩),
    (⟨⟨(26459043504439 : Int), 199999999999⟩, ⟨(33073804380549 : Int), 249999999999⟩⟩, ⟨⟨(105576353193427 : Int), 999999999999⟩, ⟨(154459324111129 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12522636947831 : Int), 999999999999⟩, ⟨(1565329618479 : Int), 124999999999⟩⟩, ⟨⟨(5438215079633 : Int), 499999999999⟩, ⟨(3494067644281 : Int), 249999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(11779143227171 : Int), 999999999999⟩, ⟨(2944785806793 : Int), 249999999999⟩⟩, ⟨⟨(1035106152771 : Int), 99999999999⟩, ⟨(13051894712341 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(3272052322329 : Int), 249999999999⟩, ⟨(13088209289317 : Int), 999999999999⟩⟩, ⟨⟨(5827842783539 : Int), 499999999999⟩, ⟨(7189357390673 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨5, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf5

namespace Leaf6

/-- Leaf 3550 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨6, by decide⟩
  hi := CT755Cell19.leafHi ⟨6, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(2225578792117 : Int), 15624999999⟩, ⟨(142437042695489 : Int), 999999999999⟩⟩, ⟨⟨(75362120187 : Int), 624999999⟩, ⟨(40340141621303 : Int), 249999999999⟩⟩),
    (⟨⟨(2225578792117 : Int), 15624999999⟩, ⟨(142437042695489 : Int), 999999999999⟩⟩, ⟨⟨(75362120187 : Int), 624999999⟩, ⟨(40340141621303 : Int), 249999999999⟩⟩),
    (⟨⟨(138939354175539 : Int), 999999999999⟩, ⟨(6946967708777 : Int), 49999999999⟩⟩, ⟨⟨(112477763836399 : Int), 999999999999⟩, ⟨(32222377888539 : Int), 199999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(3272052322329 : Int), 249999999999⟩, ⟨(13088209289317 : Int), 999999999999⟩⟩, ⟨⟨(5827842783539 : Int), 499999999999⟩, ⟨(7189357390673 : Int), 499999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(6196903870723 : Int), 499999999999⟩, ⟨(12393807741447 : Int), 999999999999⟩⟩, ⟨⟨(11160425575747 : Int), 999999999999⟩, ⟨(1689387100549 : Int), 124999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(3272052322329 : Int), 249999999999⟩, ⟨(13088209289317 : Int), 999999999999⟩⟩, ⟨⟨(5827842783539 : Int), 499999999999⟩, ⟨(7189357390673 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨6, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf6

namespace Leaf7

/-- Leaf 3551 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨7, by decide⟩
  hi := CT755Cell19.leafHi ⟨7, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(122628301852289 : Int), 999999999999⟩, ⟨(12262830185229 : Int), 99999999999⟩⟩, ⟨⟨(802787042719 : Int), 7999999999⟩, ⟨(141441165837659 : Int), 999999999999⟩⟩),
    (⟨⟨(122628301852289 : Int), 999999999999⟩, ⟨(12262830185229 : Int), 99999999999⟩⟩, ⟨⟨(12541823933827 : Int), 124999999999⟩, ⟨(141450947627709 : Int), 999999999999⟩⟩),
    (⟨⟨(62939535090207 : Int), 499999999999⟩, ⟨(25175814036083 : Int), 199999999999⟩⟩, ⟨⟨(6162733740157 : Int), 62499999999⟩, ⟨(148217350900769 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12522636947831 : Int), 999999999999⟩, ⟨(1565329618479 : Int), 124999999999⟩⟩, ⟨⟨(5438215079633 : Int), 499999999999⟩, ⟨(3494067644281 : Int), 249999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2441050678789 : Int), 199999999999⟩, ⟨(6102626696973 : Int), 499999999999⟩⟩, ⟨⟨(5439769160223 : Int), 499999999999⟩, ⟨(20938203507 : Int), 1562499999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2289174537603 : Int), 199999999999⟩, ⟨(715367043001 : Int), 62499999999⟩⟩, ⟨⟨(1174057253401 : Int), 124999999999⟩, ⟨(13183236908577 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨7, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf7

namespace Leaf8

/-- Leaf 3552 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨8, by decide⟩
  hi := CT755Cell19.leafHi ⟨8, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(128630762216317 : Int), 999999999999⟩, ⟨(64315381108159 : Int), 499999999999⟩⟩, ⟨⟨(2127429494497 : Int), 19999999999⟩, ⟨(147569832084889 : Int), 999999999999⟩⟩),
    (⟨⟨(67682334793501 : Int), 499999999999⟩, ⟨(135364669587003 : Int), 999999999999⟩⟩, ⟨⟨(2249690244839 : Int), 19999999999⟩, ⟨(38725332511877 : Int), 249999999999⟩⟩),
    (⟨⟨(132040650484517 : Int), 999999999999⟩, ⟨(66020325242259 : Int), 499999999999⟩⟩, ⟨⟨(104633796892843 : Int), 999999999999⟩, ⟨(154664912984609 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(3272052322329 : Int), 249999999999⟩, ⟨(13088209289317 : Int), 999999999999⟩⟩, ⟨⟨(5827842783539 : Int), 499999999999⟩, ⟨(7189357390673 : Int), 499999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(1280523776913 : Int), 99999999999⟩, ⟨(12805237769131 : Int), 999999999999⟩⟩, ⟨⟨(11658585981809 : Int), 999999999999⟩, ⟨(2771466049243 : Int), 199999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2289174537603 : Int), 199999999999⟩, ⟨(715367043001 : Int), 62499999999⟩⟩, ⟨⟨(1174057253401 : Int), 124999999999⟩, ⟨(13183236908577 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨8, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf8

namespace Leaf9

/-- Leaf 3553 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨9, by decide⟩
  hi := CT755Cell19.leafHi ⟨9, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(135849947306087 : Int), 999999999999⟩, ⟨(16981243413261 : Int), 124999999999⟩⟩, ⟨⟨(113747912647521 : Int), 999999999999⟩, ⟨(154828384782847 : Int), 999999999999⟩⟩),
    (⟨⟨(8068243694211 : Int), 62499999999⟩, ⟨(129091899107377 : Int), 999999999999⟩⟩, ⟨⟨(107573050640983 : Int), 999999999999⟩, ⟨(18438019317301 : Int), 124999999999⟩⟩),
    (⟨⟨(132514011708603 : Int), 999999999999⟩, ⟨(33128502927151 : Int), 249999999999⟩⟩, ⟨⟨(105885954302613 : Int), 999999999999⟩, ⟨(154622415191461 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12522636947831 : Int), 999999999999⟩, ⟨(1565329618479 : Int), 124999999999⟩⟩, ⟨⟨(5438215079633 : Int), 499999999999⟩, ⟨(3494067644281 : Int), 249999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(1280523776913 : Int), 99999999999⟩, ⟨(12805237769131 : Int), 999999999999⟩⟩, ⟨⟨(11658585981809 : Int), 999999999999⟩, ⟨(2771466049243 : Int), 199999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨9, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf9

namespace Leaf10

/-- Leaf 3554 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨10, by decide⟩
  hi := CT755Cell19.leafHi ⟨10, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(17776451303827 : Int), 124999999999⟩, ⟨(142211610430617 : Int), 999999999999⟩⟩, ⟨⟨(120041393881591 : Int), 999999999999⟩, ⟨(10085251460499 : Int), 62499999999⟩⟩),
    (⟨⟨(17776451303827 : Int), 124999999999⟩, ⟨(142211610430617 : Int), 999999999999⟩⟩, ⟨⟨(7503280545537 : Int), 62499999999⟩, ⟨(32271153826667 : Int), 199999999999⟩⟩),
    (⟨⟨(34679864408121 : Int), 249999999999⟩, ⟨(27743891526497 : Int), 199999999999⟩⟩, ⟨⟨(2796356284541 : Int), 24999999999⟩, ⟨(40291750318423 : Int), 249999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(3272052322329 : Int), 249999999999⟩, ⟨(13088209289317 : Int), 999999999999⟩⟩, ⟨⟨(5827842783539 : Int), 499999999999⟩, ⟨(7189357390673 : Int), 499999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(3334833044527 : Int), 249999999999⟩, ⟨(13339332178109 : Int), 999999999999⟩⟩, ⟨⟨(12341127287713 : Int), 999999999999⟩, ⟨(7133935505461 : Int), 499999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨10, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf10

namespace Leaf11

/-- Leaf 3555 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨11, by decide⟩
  hi := CT755Cell19.leafHi ⟨11, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(122255883271389 : Int), 999999999999⟩, ⟨(12225588327139 : Int), 99999999999⟩⟩, ⟨⟨(98826158837299 : Int), 999999999999⟩, ⟨(70933758391897 : Int), 499999999999⟩⟩),
    (⟨⟨(122255883271389 : Int), 999999999999⟩, ⟨(12225588327139 : Int), 99999999999⟩⟩, ⟨⟨(98812935694429 : Int), 999999999999⟩, ⟨(141876727226081 : Int), 999999999999⟩⟩),
    (⟨⟨(125496779110787 : Int), 999999999999⟩, ⟨(31374194777697 : Int), 249999999999⟩⟩, ⟨⟨(24233880855407 : Int), 249999999999⟩, ⟨(74334358531803 : Int), 499999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12522636947831 : Int), 999999999999⟩, ⟨(1565329618479 : Int), 124999999999⟩⟩, ⟨⟨(5438215079633 : Int), 499999999999⟩, ⟨(3494067644281 : Int), 249999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(11071460630571 : Int), 999999999999⟩, ⟨(2767865157643 : Int), 249999999999⟩⟩, ⟨⟨(1174507136323 : Int), 124999999999⟩, ⟨(6262359621961 : Int), 499999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2289174537603 : Int), 199999999999⟩, ⟨(715367043001 : Int), 62499999999⟩⟩, ⟨⟨(1174057253401 : Int), 124999999999⟩, ⟨(13183236908577 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨11, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf11

namespace Leaf12

/-- Leaf 3556 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨12, by decide⟩
  hi := CT755Cell19.leafHi ⟨12, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(128749670100203 : Int), 999999999999⟩, ⟨(32187417525051 : Int), 249999999999⟩⟩, ⟨⟨(106048918501599 : Int), 999999999999⟩, ⟨(148008722670199 : Int), 999999999999⟩⟩),
    (⟨⟨(33872450594751 : Int), 249999999999⟩, ⟨(27097960475801 : Int), 199999999999⟩⟩, ⟨⟨(56076217348329 : Int), 499999999999⟩, ⟨(155360241017499 : Int), 999999999999⟩⟩),
    (⟨⟨(66081355255863 : Int), 499999999999⟩, ⟨(132162710511727 : Int), 999999999999⟩⟩, ⟨⟨(104294161283803 : Int), 999999999999⟩, ⟨(38775549659 : Int), 249999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(3272052322329 : Int), 249999999999⟩, ⟨(13088209289317 : Int), 999999999999⟩⟩, ⟨⟨(5827842783539 : Int), 499999999999⟩, ⟨(7189357390673 : Int), 499999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(11779143227171 : Int), 999999999999⟩, ⟨(2944785806793 : Int), 249999999999⟩⟩, ⟨⟨(1035106152771 : Int), 99999999999⟩, ⟨(13051894712341 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2289174537603 : Int), 199999999999⟩, ⟨(715367043001 : Int), 62499999999⟩⟩, ⟨⟨(1174057253401 : Int), 124999999999⟩, ⟨(13183236908577 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨12, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf12

namespace Leaf13

/-- Leaf 3557 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨13, by decide⟩
  hi := CT755Cell19.leafHi ⟨13, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(67971252493159 : Int), 499999999999⟩, ⟨(135942504986319 : Int), 999999999999⟩⟩, ⟨⟨(28321684394593 : Int), 249999999999⟩, ⟨(38832045732841 : Int), 249999999999⟩⟩),
    (⟨⟨(129179852374601 : Int), 999999999999⟩, ⟨(64589926187301 : Int), 499999999999⟩⟩, ⟨⟨(107131987419687 : Int), 999999999999⟩, ⟨(924864977277 : Int), 6249999999⟩⟩),
    (⟨⟨(66302148269757 : Int), 499999999999⟩, ⟨(26520859307903 : Int), 199999999999⟩⟩, ⟨⟨(105417845010419 : Int), 999999999999⟩, ⟨(155096347071227 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12522636947831 : Int), 999999999999⟩, ⟨(1565329618479 : Int), 124999999999⟩⟩, ⟨⟨(5438215079633 : Int), 499999999999⟩, ⟨(3494067644281 : Int), 249999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(11779143227171 : Int), 999999999999⟩, ⟨(2944785806793 : Int), 249999999999⟩⟩, ⟨⟨(1035106152771 : Int), 99999999999⟩, ⟨(13051894712341 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨13, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf13

namespace Leaf14

/-- Leaf 3558 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨14, by decide⟩
  hi := CT755Cell19.leafHi ⟨14, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(35687564887237 : Int), 249999999999⟩, ⟨(142750259548949 : Int), 999999999999⟩⟩, ⟨⟨(120425053064803 : Int), 999999999999⟩, ⟨(40507005410271 : Int), 249999999999⟩⟩),
    (⟨⟨(35687564887237 : Int), 249999999999⟩, ⟨(142750259548949 : Int), 999999999999⟩⟩, ⟨⟨(60219255187701 : Int), 499999999999⟩, ⟨(162018018816237 : Int), 999999999999⟩⟩),
    (⟨⟨(139244879666051 : Int), 999999999999⟩, ⟨(34811219916513 : Int), 249999999999⟩⟩, ⟨⟨(56129045140713 : Int), 499999999999⟩, ⟨(32358241109673 : Int), 199999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(3272052322329 : Int), 249999999999⟩, ⟨(13088209289317 : Int), 999999999999⟩⟩, ⟨⟨(5827842783539 : Int), 499999999999⟩, ⟨(7189357390673 : Int), 499999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(6196903870723 : Int), 499999999999⟩, ⟨(12393807741447 : Int), 999999999999⟩⟩, ⟨⟨(11160425575747 : Int), 999999999999⟩, ⟨(1689387100549 : Int), 124999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨14, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf14

namespace Leaf15

/-- Leaf 3559 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨15, by decide⟩
  hi := CT755Cell19.leafHi ⟨15, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(122628301852289 : Int), 999999999999⟩, ⟨(12262830185229 : Int), 99999999999⟩⟩, ⟨⟨(12541823933827 : Int), 124999999999⟩, ⟨(141450947627709 : Int), 999999999999⟩⟩),
    (⟨⟨(122628301852289 : Int), 999999999999⟩, ⟨(12262830185229 : Int), 99999999999⟩⟩, ⟨⟨(802787042719 : Int), 7999999999⟩, ⟨(141441165837659 : Int), 999999999999⟩⟩),
    (⟨⟨(62939535090207 : Int), 499999999999⟩, ⟨(25175814036083 : Int), 199999999999⟩⟩, ⟨⟨(6162733740157 : Int), 62499999999⟩, ⟨(148217350900769 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2289174537603 : Int), 199999999999⟩, ⟨(715367043001 : Int), 62499999999⟩⟩, ⟨⟨(1174057253401 : Int), 124999999999⟩, ⟨(13183236908577 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2441050678789 : Int), 199999999999⟩, ⟨(6102626696973 : Int), 499999999999⟩⟩, ⟨⟨(5439769160223 : Int), 499999999999⟩, ⟨(20938203507 : Int), 1562499999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12522636947831 : Int), 999999999999⟩, ⟨(1565329618479 : Int), 124999999999⟩⟩, ⟨⟨(5438215079633 : Int), 499999999999⟩, ⟨(3494067644281 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨15, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf15

namespace Leaf16

/-- Leaf 3560 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨16, by decide⟩
  hi := CT755Cell19.leafHi ⟨16, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(8068243694211 : Int), 62499999999⟩, ⟨(129091899107377 : Int), 999999999999⟩⟩, ⟨⟨(107573050640983 : Int), 999999999999⟩, ⟨(18438019317301 : Int), 124999999999⟩⟩),
    (⟨⟨(135849947306087 : Int), 999999999999⟩, ⟨(16981243413261 : Int), 124999999999⟩⟩, ⟨⟨(113747912647521 : Int), 999999999999⟩, ⟨(154828384782847 : Int), 999999999999⟩⟩),
    (⟨⟨(132514011708603 : Int), 999999999999⟩, ⟨(33128502927151 : Int), 249999999999⟩⟩, ⟨⟨(105885954302613 : Int), 999999999999⟩, ⟨(154622415191461 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(1280523776913 : Int), 99999999999⟩, ⟨(12805237769131 : Int), 999999999999⟩⟩, ⟨⟨(11658585981809 : Int), 999999999999⟩, ⟨(2771466049243 : Int), 199999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12522636947831 : Int), 999999999999⟩, ⟨(1565329618479 : Int), 124999999999⟩⟩, ⟨⟨(5438215079633 : Int), 499999999999⟩, ⟨(3494067644281 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨16, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf16

namespace Leaf17

/-- Leaf 3561 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨17, by decide⟩
  hi := CT755Cell19.leafHi ⟨17, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(67682334793501 : Int), 499999999999⟩, ⟨(135364669587003 : Int), 999999999999⟩⟩, ⟨⟨(2249690244839 : Int), 19999999999⟩, ⟨(38725332511877 : Int), 249999999999⟩⟩),
    (⟨⟨(128630762216317 : Int), 999999999999⟩, ⟨(64315381108159 : Int), 499999999999⟩⟩, ⟨⟨(2127429494497 : Int), 19999999999⟩, ⟨(147569832084889 : Int), 999999999999⟩⟩),
    (⟨⟨(132040650484517 : Int), 999999999999⟩, ⟨(66020325242259 : Int), 499999999999⟩⟩, ⟨⟨(104633796892843 : Int), 999999999999⟩, ⟨(154664912984609 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2289174537603 : Int), 199999999999⟩, ⟨(715367043001 : Int), 62499999999⟩⟩, ⟨⟨(1174057253401 : Int), 124999999999⟩, ⟨(13183236908577 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(1280523776913 : Int), 99999999999⟩, ⟨(12805237769131 : Int), 999999999999⟩⟩, ⟨⟨(11658585981809 : Int), 999999999999⟩, ⟨(2771466049243 : Int), 199999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(3272052322329 : Int), 249999999999⟩, ⟨(13088209289317 : Int), 999999999999⟩⟩, ⟨⟨(5827842783539 : Int), 499999999999⟩, ⟨(7189357390673 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨17, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf17

namespace Leaf18

/-- Leaf 3562 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨18, by decide⟩
  hi := CT755Cell19.leafHi ⟨18, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(17776451303827 : Int), 124999999999⟩, ⟨(142211610430617 : Int), 999999999999⟩⟩, ⟨⟨(7503280545537 : Int), 62499999999⟩, ⟨(32271153826667 : Int), 199999999999⟩⟩),
    (⟨⟨(17776451303827 : Int), 124999999999⟩, ⟨(142211610430617 : Int), 999999999999⟩⟩, ⟨⟨(120041393881591 : Int), 999999999999⟩, ⟨(10085251460499 : Int), 62499999999⟩⟩),
    (⟨⟨(34679864408121 : Int), 249999999999⟩, ⟨(27743891526497 : Int), 199999999999⟩⟩, ⟨⟨(2796356284541 : Int), 24999999999⟩, ⟨(40291750318423 : Int), 249999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(3334833044527 : Int), 249999999999⟩, ⟨(13339332178109 : Int), 999999999999⟩⟩, ⟨⟨(12341127287713 : Int), 999999999999⟩, ⟨(7133935505461 : Int), 499999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(3272052322329 : Int), 249999999999⟩, ⟨(13088209289317 : Int), 999999999999⟩⟩, ⟨⟨(5827842783539 : Int), 499999999999⟩, ⟨(7189357390673 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨18, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf18

namespace Leaf19

/-- Leaf 3563 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨19, by decide⟩
  hi := CT755Cell19.leafHi ⟨19, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(122255883271389 : Int), 999999999999⟩, ⟨(12225588327139 : Int), 99999999999⟩⟩, ⟨⟨(98812935694429 : Int), 999999999999⟩, ⟨(141876727226081 : Int), 999999999999⟩⟩),
    (⟨⟨(122255883271389 : Int), 999999999999⟩, ⟨(12225588327139 : Int), 99999999999⟩⟩, ⟨⟨(98826158837299 : Int), 999999999999⟩, ⟨(70933758391897 : Int), 499999999999⟩⟩),
    (⟨⟨(125496779110787 : Int), 999999999999⟩, ⟨(31374194777697 : Int), 249999999999⟩⟩, ⟨⟨(24233880855407 : Int), 249999999999⟩, ⟨(74334358531803 : Int), 499999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2289174537603 : Int), 199999999999⟩, ⟨(715367043001 : Int), 62499999999⟩⟩, ⟨⟨(1174057253401 : Int), 124999999999⟩, ⟨(13183236908577 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(11071460630571 : Int), 999999999999⟩, ⟨(2767865157643 : Int), 249999999999⟩⟩, ⟨⟨(1174507136323 : Int), 124999999999⟩, ⟨(6262359621961 : Int), 499999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12522636947831 : Int), 999999999999⟩, ⟨(1565329618479 : Int), 124999999999⟩⟩, ⟨⟨(5438215079633 : Int), 499999999999⟩, ⟨(3494067644281 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨19, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf19

namespace Leaf20

/-- Leaf 3564 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨20, by decide⟩
  hi := CT755Cell19.leafHi ⟨20, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(129179852374601 : Int), 999999999999⟩, ⟨(64589926187301 : Int), 499999999999⟩⟩, ⟨⟨(107131987419687 : Int), 999999999999⟩, ⟨(924864977277 : Int), 6249999999⟩⟩),
    (⟨⟨(67971252493159 : Int), 499999999999⟩, ⟨(135942504986319 : Int), 999999999999⟩⟩, ⟨⟨(28321684394593 : Int), 249999999999⟩, ⟨(38832045732841 : Int), 249999999999⟩⟩),
    (⟨⟨(66302148269757 : Int), 499999999999⟩, ⟨(26520859307903 : Int), 199999999999⟩⟩, ⟨⟨(105417845010419 : Int), 999999999999⟩, ⟨(155096347071227 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(11779143227171 : Int), 999999999999⟩, ⟨(2944785806793 : Int), 249999999999⟩⟩, ⟨⟨(1035106152771 : Int), 99999999999⟩, ⟨(13051894712341 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12522636947831 : Int), 999999999999⟩, ⟨(1565329618479 : Int), 124999999999⟩⟩, ⟨⟨(5438215079633 : Int), 499999999999⟩, ⟨(3494067644281 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨20, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf20

namespace Leaf21

/-- Leaf 3565 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨21, by decide⟩
  hi := CT755Cell19.leafHi ⟨21, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(33872450594751 : Int), 249999999999⟩, ⟨(27097960475801 : Int), 199999999999⟩⟩, ⟨⟨(56076217348329 : Int), 499999999999⟩, ⟨(155360241017499 : Int), 999999999999⟩⟩),
    (⟨⟨(128749670100203 : Int), 999999999999⟩, ⟨(32187417525051 : Int), 249999999999⟩⟩, ⟨⟨(106048918501599 : Int), 999999999999⟩, ⟨(148008722670199 : Int), 999999999999⟩⟩),
    (⟨⟨(66081355255863 : Int), 499999999999⟩, ⟨(132162710511727 : Int), 999999999999⟩⟩, ⟨⟨(104294161283803 : Int), 999999999999⟩, ⟨(38775549659 : Int), 249999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2289174537603 : Int), 199999999999⟩, ⟨(715367043001 : Int), 62499999999⟩⟩, ⟨⟨(1174057253401 : Int), 124999999999⟩, ⟨(13183236908577 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(11779143227171 : Int), 999999999999⟩, ⟨(2944785806793 : Int), 249999999999⟩⟩, ⟨⟨(1035106152771 : Int), 99999999999⟩, ⟨(13051894712341 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(3272052322329 : Int), 249999999999⟩, ⟨(13088209289317 : Int), 999999999999⟩⟩, ⟨⟨(5827842783539 : Int), 499999999999⟩, ⟨(7189357390673 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨21, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf21

namespace Leaf22

/-- Leaf 3566 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨22, by decide⟩
  hi := CT755Cell19.leafHi ⟨22, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(35687564887237 : Int), 249999999999⟩, ⟨(142750259548949 : Int), 999999999999⟩⟩, ⟨⟨(60219255187701 : Int), 499999999999⟩, ⟨(162018018816237 : Int), 999999999999⟩⟩),
    (⟨⟨(35687564887237 : Int), 249999999999⟩, ⟨(142750259548949 : Int), 999999999999⟩⟩, ⟨⟨(120425053064803 : Int), 999999999999⟩, ⟨(40507005410271 : Int), 249999999999⟩⟩),
    (⟨⟨(139244879666051 : Int), 999999999999⟩, ⟨(34811219916513 : Int), 249999999999⟩⟩, ⟨⟨(56129045140713 : Int), 499999999999⟩, ⟨(32358241109673 : Int), 199999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(6196903870723 : Int), 499999999999⟩, ⟨(12393807741447 : Int), 999999999999⟩⟩, ⟨⟨(11160425575747 : Int), 999999999999⟩, ⟨(1689387100549 : Int), 124999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(3272052322329 : Int), 249999999999⟩, ⟨(13088209289317 : Int), 999999999999⟩⟩, ⟨⟨(5827842783539 : Int), 499999999999⟩, ⟨(7189357390673 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨22, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf22

namespace Leaf23

/-- Leaf 3567 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨23, by decide⟩
  hi := CT755Cell19.leafHi ⟨23, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(122488606110973 : Int), 999999999999⟩, ⟨(61244303055487 : Int), 499999999999⟩⟩, ⟨⟨(99048612530671 : Int), 999999999999⟩, ⟨(142113650328769 : Int), 999999999999⟩⟩),
    (⟨⟨(122488606110973 : Int), 999999999999⟩, ⟨(61244303055487 : Int), 499999999999⟩⟩, ⟨⟨(99048612530671 : Int), 999999999999⟩, ⟨(142113650328769 : Int), 999999999999⟩⟩),
    (⟨⟨(5029426849119 : Int), 39999999999⟩, ⟨(15716958903497 : Int), 124999999999⟩⟩, ⟨⟨(97202393520701 : Int), 999999999999⟩, ⟨(37224498596477 : Int), 249999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2289174537603 : Int), 199999999999⟩, ⟨(715367043001 : Int), 62499999999⟩⟩, ⟨⟨(1174057253401 : Int), 124999999999⟩, ⟨(13183236908577 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2441050678789 : Int), 199999999999⟩, ⟨(6102626696973 : Int), 499999999999⟩⟩, ⟨⟨(5439769160223 : Int), 499999999999⟩, ⟨(20938203507 : Int), 1562499999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2289174537603 : Int), 199999999999⟩, ⟨(715367043001 : Int), 62499999999⟩⟩, ⟨⟨(1174057253401 : Int), 124999999999⟩, ⟨(13183236908577 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨23, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf23

namespace Leaf24

/-- Leaf 3568 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨24, by decide⟩
  hi := CT755Cell19.leafHi ⟨24, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(128947733871173 : Int), 999999999999⟩, ⟨(64473866935587 : Int), 499999999999⟩⟩, ⟨⟨(13288059749427 : Int), 124999999999⟩, ⟨(18521269065567 : Int), 124999999999⟩⟩),
    (⟨⟨(135698234922297 : Int), 999999999999⟩, ⟨(67849117461149 : Int), 499999999999⟩⟩, ⟨⟨(14050759791347 : Int), 124999999999⟩, ⟨(38885163845249 : Int), 249999999999⟩⟩),
    (⟨⟨(66183012389451 : Int), 499999999999⟩, ⟨(132366024778903 : Int), 999999999999⟩⟩, ⟨⟨(52251415473861 : Int), 499999999999⟩, ⟨(2426693158681 : Int), 15624999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(1280523776913 : Int), 99999999999⟩, ⟨(12805237769131 : Int), 999999999999⟩⟩, ⟨⟨(11658585981809 : Int), 999999999999⟩, ⟨(2771466049243 : Int), 199999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2289174537603 : Int), 199999999999⟩, ⟨(715367043001 : Int), 62499999999⟩⟩, ⟨⟨(1174057253401 : Int), 124999999999⟩, ⟨(13183236908577 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨24, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf24

namespace Leaf25

/-- Leaf 3569 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨25, by decide⟩
  hi := CT755Cell19.leafHi ⟨25, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(135698234922297 : Int), 999999999999⟩, ⟨(67849117461149 : Int), 499999999999⟩⟩, ⟨⟨(14050759791347 : Int), 124999999999⟩, ⟨(38885163845249 : Int), 249999999999⟩⟩),
    (⟨⟨(128947733871173 : Int), 999999999999⟩, ⟨(64473866935587 : Int), 499999999999⟩⟩, ⟨⟨(13288059749427 : Int), 124999999999⟩, ⟨(18521269065567 : Int), 124999999999⟩⟩),
    (⟨⟨(66183012389451 : Int), 499999999999⟩, ⟨(132366024778903 : Int), 999999999999⟩⟩, ⟨⟨(52251415473861 : Int), 499999999999⟩, ⟨(2426693158681 : Int), 15624999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2289174537603 : Int), 199999999999⟩, ⟨(715367043001 : Int), 62499999999⟩⟩, ⟨⟨(1174057253401 : Int), 124999999999⟩, ⟨(13183236908577 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(1280523776913 : Int), 99999999999⟩, ⟨(12805237769131 : Int), 999999999999⟩⟩, ⟨⟨(11658585981809 : Int), 999999999999⟩, ⟨(2771466049243 : Int), 199999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨25, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf25

namespace Leaf26

/-- Leaf 3570 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨26, by decide⟩
  hi := CT755Cell19.leafHi ⟨26, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(35635161497663 : Int), 249999999999⟩, ⟨(142540645990653 : Int), 999999999999⟩⟩, ⟨⟨(119971985215481 : Int), 999999999999⟩, ⟨(16199504400543 : Int), 99999999999⟩⟩),
    (⟨⟨(35635161497663 : Int), 249999999999⟩, ⟨(142540645990653 : Int), 999999999999⟩⟩, ⟨⟨(119971985215481 : Int), 999999999999⟩, ⟨(16199504400543 : Int), 99999999999⟩⟩),
    (⟨⟨(69520206692457 : Int), 499999999999⟩, ⟨(27808082676983 : Int), 199999999999⟩⟩, ⟨⟨(2792929541031 : Int), 24999999999⟩, ⟨(161813919162209 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(3334833044527 : Int), 249999999999⟩, ⟨(13339332178109 : Int), 999999999999⟩⟩, ⟨⟨(12341127287713 : Int), 999999999999⟩, ⟨(7133935505461 : Int), 499999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨26, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf26

namespace Leaf27

/-- Leaf 3571 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨27, by decide⟩
  hi := CT755Cell19.leafHi ⟨27, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(953784496773 : Int), 7812499999⟩, ⟨(24416883117389 : Int), 199999999999⟩⟩, ⟨⟨(97398917535121 : Int), 999999999999⟩, ⟨(35639391760907 : Int), 249999999999⟩⟩),
    (⟨⟨(953784496773 : Int), 7812499999⟩, ⟨(24416883117389 : Int), 199999999999⟩⟩, ⟨⟨(97398917535121 : Int), 999999999999⟩, ⟨(35639391760907 : Int), 249999999999⟩⟩),
    (⟨⟨(125320765968977 : Int), 999999999999⟩, ⟨(62660382984489 : Int), 499999999999⟩⟩, ⟨⟨(47695563730103 : Int), 499999999999⟩, ⟨(37342269588207 : Int), 249999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2289174537603 : Int), 199999999999⟩, ⟨(715367043001 : Int), 62499999999⟩⟩, ⟨⟨(1174057253401 : Int), 124999999999⟩, ⟨(13183236908577 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(11071460630571 : Int), 999999999999⟩, ⟨(2767865157643 : Int), 249999999999⟩⟩, ⟨⟨(1174507136323 : Int), 124999999999⟩, ⟨(6262359621961 : Int), 499999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2289174537603 : Int), 199999999999⟩, ⟨(715367043001 : Int), 62499999999⟩⟩, ⟨⟨(1174057253401 : Int), 124999999999⟩, ⟨(13183236908577 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨27, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf27

namespace Leaf28

/-- Leaf 3572 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨28, by decide⟩
  hi := CT755Cell19.leafHi ⟨28, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(32259173071369 : Int), 249999999999⟩, ⟨(129036692285477 : Int), 999999999999⟩⟩, ⟨⟨(52936144490107 : Int), 499999999999⟩, ⟨(74316879539651 : Int), 499999999999⟩⟩),
    (⟨⟨(27158370073947 : Int), 199999999999⟩, ⟨(16973981296217 : Int), 124999999999⟩⟩, ⟨⟨(55978004517911 : Int), 499999999999⟩, ⟨(4875871846563 : Int), 31249999999⟩⟩),
    (⟨⟨(26491468280491 : Int), 199999999999⟩, ⟨(16557167675307 : Int), 124999999999⟩⟩, ⟨⟨(104047534776639 : Int), 999999999999⟩, ⟨(38942269041587 : Int), 249999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(11779143227171 : Int), 999999999999⟩, ⟨(2944785806793 : Int), 249999999999⟩⟩, ⟨⟨(1035106152771 : Int), 99999999999⟩, ⟨(13051894712341 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2289174537603 : Int), 199999999999⟩, ⟨(715367043001 : Int), 62499999999⟩⟩, ⟨⟨(1174057253401 : Int), 124999999999⟩, ⟨(13183236908577 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨28, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf28

namespace Leaf29

/-- Leaf 3573 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨29, by decide⟩
  hi := CT755Cell19.leafHi ⟨29, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(27158370073947 : Int), 199999999999⟩, ⟨(16973981296217 : Int), 124999999999⟩⟩, ⟨⟨(55978004517911 : Int), 499999999999⟩, ⟨(4875871846563 : Int), 31249999999⟩⟩),
    (⟨⟨(32259173071369 : Int), 249999999999⟩, ⟨(129036692285477 : Int), 999999999999⟩⟩, ⟨⟨(52936144490107 : Int), 499999999999⟩, ⟨(74316879539651 : Int), 499999999999⟩⟩),
    (⟨⟨(26491468280491 : Int), 199999999999⟩, ⟨(16557167675307 : Int), 124999999999⟩⟩, ⟨⟨(104047534776639 : Int), 999999999999⟩, ⟨(38942269041587 : Int), 249999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2289174537603 : Int), 199999999999⟩, ⟨(715367043001 : Int), 62499999999⟩⟩, ⟨⟨(1174057253401 : Int), 124999999999⟩, ⟨(13183236908577 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(11779143227171 : Int), 999999999999⟩, ⟨(2944785806793 : Int), 249999999999⟩⟩, ⟨⟨(1035106152771 : Int), 99999999999⟩, ⟨(13051894712341 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨29, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf29

namespace Leaf30

/-- Leaf 3574 (`main`, depth 5): the parameterized certificate. -/
def p : P755Main where
  lo := CT755Cell19.leafLo ⟨30, by decide⟩
  hi := CT755Cell19.leafHi ⟨30, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![
    (⟨⟨(143078962137611 : Int), 999999999999⟩, ⟨(35769740534403 : Int), 249999999999⟩⟩, ⟨⟨(6015346655379 : Int), 49999999999⟩, ⟨(10168390946911 : Int), 62499999999⟩⟩),
    (⟨⟨(143078962137611 : Int), 999999999999⟩, ⟨(35769740534403 : Int), 249999999999⟩⟩, ⟨⟨(6015346655379 : Int), 49999999999⟩, ⟨(10168390946911 : Int), 62499999999⟩⟩),
    (⟨⟨(139565510623563 : Int), 999999999999⟩, ⟨(34891377655891 : Int), 249999999999⟩⟩, ⟨⟨(112064016668583 : Int), 999999999999⟩, ⟨(162476828130463 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(6196903870723 : Int), 499999999999⟩, ⟨(12393807741447 : Int), 999999999999⟩⟩, ⟨⟨(11160425575747 : Int), 999999999999⟩, ⟨(1689387100549 : Int), 124999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (cert755Main p)) (cert755Main p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (cert755Main p) = true :=
  checkNLI6_of_packed755K (cert755Main p)
    (by intro i; fin_cases i <;> norm_num [cert755Main, p, P755Main.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((cert755Main p).cq i).toQ : ℝ) - (((cert755Main p).lo i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafLo, P755Main.lo, P755Main.cq, P755Main.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((cert755Main p).hi i).toQ : ℝ) - (((cert755Main p).cq i).toQ : ℝ) ≤ (((cert755Main p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert755Main, p, CT755Cell19.leafHi, P755Main.hi, P755Main.cq, P755Main.wq, QR.toQ]

noncomputable def ctxC : NLCtx (cert755Main p) :=
  mkCtx (cert755Main p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (cert755Main p).nodes.map nodeShape = templateShapes755Main :=
  shape755Main p

/-- The leaf closes: the main disjunct holds on the leaf box. -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨30, by decide⟩).mem x) :
    SB755.bankP x :=
  leaf_target_pos_main (cert755Main p) ctxC leafCheck leafShape x hx

end Leaf30

end

end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
