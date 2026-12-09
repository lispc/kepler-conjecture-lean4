/-
Kepler.Text.TaylorSecond.NLI6.LP829Res.Root325res — lane `lp-v10-residual-w1` (2026-12-09).
End-to-end assembly for LP #104 (`3253650737`): sign tree + main tree + discriminant
identity + monotone |d4| in x4. Closes the statement shape of `lpIneqStatement_104`.
Generated whole-file by `emit_wave325.py`. Trust: no axiom/sorry/admit/native_decide.
-/
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Align325
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh325S_00
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh325M_00
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh325M_01
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh325M_02
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh325M_03
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh325M_04
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh325M_05
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh325M_06
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh325M_07
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh325M_08
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh325M_09
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh325M_10

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace LP829Res

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6.LP829Family

set_option autoImplicit false
set_option maxHeartbeats 4000000

def rootBoxRes325 : BoxN 5 :=
  (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5)

def topTree325S : PosTreeN 5 (fun x => 0 < res325TargetS x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh325S_00.sub_0_pos))

theorem topTree325S_covers : topTree325S.coversB = true := by decide +kernel

theorem mainS325_pos : ∀ x, rootBoxRes325.mem x → 0 < res325TargetS x :=
  fun _ hx => PosTreeN.covers_point topTree325S topTree325S_covers hx

def topTree325M : PosTreeN 5 (fun x => 0 < res325TargetM x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(691 : Int), 199⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 0 ⟨(113 : Int), 49⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(113 : Int), 49⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 4 ⟨(113 : Int), 49⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(113 : Int), 49⟩] : BoxN 5) (Sh325M_00.sub_0_pos))
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh325M_01.sub_1_pos)))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh325M_01.sub_2_pos)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh325M_02.sub_3_pos)))
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(113 : Int), 49⟩
          (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 4 ⟨(113 : Int), 49⟩
            (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(113 : Int), 49⟩] : BoxN 5) 3 ⟨(1293 : Int), 399⟩
              (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(113 : Int), 49⟩] : BoxN 5) 0 ⟨(239 : Int), 99⟩
                (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(113 : Int), 49⟩] : BoxN 5) (Sh325M_02.sub_4_pos))
                (PosTreeN.node (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(113 : Int), 49⟩] : BoxN 5) 1 ⟨(213 : Int), 99⟩
                  (PosTreeN.node (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(113 : Int), 49⟩] : BoxN 5) 2 ⟨(213 : Int), 99⟩
                    (PosTreeN.node (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1293 : Int), 399⟩, ⟨(113 : Int), 49⟩] : BoxN 5) 4 ⟨(213 : Int), 99⟩
                      (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1293 : Int), 399⟩, ⟨(213 : Int), 99⟩] : BoxN 5) (Sh325M_03.sub_5_pos))
                      (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(213 : Int), 99⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1293 : Int), 399⟩, ⟨(113 : Int), 49⟩] : BoxN 5) (Sh325M_04.sub_6_pos)))
                    (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(113 : Int), 49⟩] : BoxN 5) (Sh325M_04.sub_7_pos)))
                  (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(113 : Int), 49⟩] : BoxN 5) (Sh325M_04.sub_8_pos))))
              (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1293 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(113 : Int), 49⟩] : BoxN 5) (Sh325M_05.sub_9_pos)))
            (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(1293 : Int), 399⟩
              (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 0 ⟨(239 : Int), 99⟩
                (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh325M_05.sub_10_pos))
                (PosTreeN.node (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(213 : Int), 99⟩
                  (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh325M_06.sub_11_pos))
                  (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh325M_06.sub_12_pos))))
              (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1293 : Int), 399⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh325M_07.sub_13_pos))))
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh325M_07.sub_14_pos)))
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh325M_08.sub_15_pos))))
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 0 ⟨(113 : Int), 49⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(113 : Int), 49⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh325M_08.sub_16_pos))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh325M_09.sub_17_pos)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh325M_09.sub_18_pos)))
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(113 : Int), 49⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh325M_10.sub_19_pos))
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh325M_10.sub_20_pos)))))

theorem topTree325M_covers : topTree325M.coversB = true := by decide +kernel

theorem mainM325_pos : ∀ x, rootBoxRes325.mem x → 0 < res325TargetM x :=
  fun _ hx => PosTreeN.covers_point topTree325M topTree325M_covers hx

/-! ## Box membership helper + x4-square helper -/

private theorem sq_mem_box_res325 {z : ℝ} (h1 : (2 : ℝ) ≤ z) (h2 : z ≤ 63 / 25) :
    (4 : ℝ) ≤ z * z ∧ z * z ≤ 3969 / 625 := by
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ z - 2) (by linarith : (0 : ℝ) ≤ z + 2)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 63 / 25 - z) (by linarith : (0 : ℝ) ≤ 63 / 25 + z)]

theorem mem_rootBoxRes325 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ 63 / 25) (h5 : (301 : ℝ) / 100 ≤ y5 ∧ y5 ≤ 39 / 10)
    (h6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 63 / 25) :
    rootBoxRes325.mem ![y1, y2, y3, y5, y6] := by
  intro i
  fin_cases i <;> simp only [rootBoxRes325, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num <;>
    first | exact h1 | exact h2 | exact h3 | exact h5 | exact h6

/-! ## Statement bridge for the statement shape of `lpIneqStatement_104` (`3253650737`) -/

theorem lp325_proved :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      ((2 : ℝ) ≤ y1 ∧ y1 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y2 ∧ y2 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y3 ∧ y3 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y4 ∧ y4 ≤ ((2 : ℝ) * h0)) →
      ((3.01 : ℝ) ≤ y5 ∧ y5 ≤ (3.9 : ℝ)) →
      ((2 : ℝ) ≤ y6 ∧ y6 ≤ ((2 : ℝ) * h0)) →
      (((4 : ℝ) * (yOfX x1DeltaX y1 y2 y3 y4 y5 y6)) <
        ((38.0 : ℝ) * (yOfX delta4SquaredX y1 y2 y3 y4 y5 y6))) := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith [h1.2, h2h0]⟩
  have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith [h2.2, h2h0]⟩
  have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith [h3.2, h2h0]⟩
  have hb4 : (2 : ℝ) ≤ y4 ∧ y4 ≤ 63 / 25 := ⟨h4.1, by linarith [h4.2, h2h0]⟩
  have hb5 : (301 : ℝ) / 100 ≤ y5 ∧ y5 ≤ 39 / 10 := by
    norm_num at h5 ⊢; exact h5
  have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith [h6.2, h2h0]⟩
  have hx1d : yOfX x1DeltaX y1 y2 y3 y4 y5 y6 =
      (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := rfl
  have hd4sq : yOfX delta4SquaredX y1 y2 y3 y4 y5 y6 =
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) ^ 2 := rfl
  rw [hx1d, hd4sq]
  set d4 : ℝ := deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) with hd4f
  set U : ℝ := upsX (y1 * y1) (y2 * y2) (y6 * y6) * upsX (y1 * y1) (y3 * y3) (y5 * y5) with hUf
  set b : ℝ := -(y2 * y2) * (y3 * y3) + (y2 * y2) * (y5 * y5) + (y3 * y3) * (y6 * y6)
      - (y5 * y5) * (y6 * y6) + (y1 * y1) * (-(y1 * y1) + (y2 * y2) + (y3 * y3)
        + (y5 * y5) + (y6 * y6)) - 2 * (y1 * y1) * (3969 / 625) with hbf
  have hm5 := mem_rootBoxRes325 hb1 hb2 hb3 hb5 hb6
  have hTS := mainS325_pos ![y1, y2, y3, y5, y6] hm5
  have hTM := mainM325_pos ![y1, y2, y3, y5, y6] hm5
  have hSeq : res325TargetS ![y1, y2, y3, y5, y6] = b := by
    simp only [res325TargetS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.head_cons, hbf, upsX]
    all_goals ring
  have hMeq : res325TargetM ![y1, y2, y3, y5, y6] = (39 : ℝ) * b * b - U := by
    simp only [res325TargetM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.head_cons, hbf, hUf, upsX]
    all_goals ring
  rw [hSeq] at hTS
  rw [hMeq] at hTM
  have hx4le : (y4 * y4) ≤ (3969 : ℝ) / 625 := by
    have hsq := sq_mem_box_res325 hb4.1 hb4.2
    linarith [hsq.2]
  have hx1nn : (0 : ℝ) ≤ y1 * y1 := by nlinarith [hb1.1]
  have hbf2 : d4 = b + 2 * (y1 * y1) * ((3969 : ℝ) / 625 - y4 * y4) := by
    rw [hd4f, hbf]
    unfold deltaX4
    ring
  have hbnn : (0 : ℝ) ≤ b := le_of_lt hTS
  have ht0le : (0 : ℝ) ≤ (3969 : ℝ) / 625 - y4 * y4 := by
    have hsqb := sq_mem_box_res325 hb4.1 hb4.2
    linarith [hsqb.2]
  have hterm : (0 : ℝ) ≤ 2 * (y1 * y1) * ((3969 : ℝ) / 625 - y4 * y4) := by
    nlinarith [hx1nn, ht0le]
  have hsqle : b * b ≤ d4 * d4 := by
    rw [hbf2]
    nlinarith [hbnn, hterm]
  have hdisc : (4 : ℝ) * (y1 * y1 * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
      (y5 * y5) (y6 * y6)) + d4 ^ 2 = U := by
    rw [hd4f, hUf]
    simp only [deltaX, deltaX4, upsX]
    ring
  -- 39*b² > U = 4x1Δ + d4² ≥ 4x1Δ + b² ⟹ 4x1Δ < 38b² ≤ 38d4²
  have hstep1 : (4 : ℝ) * (y1 * y1 * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
      (y5 * y5) (y6 * y6)) + b * b < (39 : ℝ) * b * b := by linarith [hTM, hdisc, hsqle]
  linarith [hstep1, hsqle]

#print axioms lp325_proved

end LP829Res
end NLI6
end Kepler.Text.TaylorSecond
