/-
Kepler.Text.TaylorSecond.NLI6.LP829Res.Root838res — lane `lp-v10-residual-w1` (2026-12-09).
End-to-end assembly for LP #114 (`8384429938`): two-condition 6D emptiness tree
(delta234-98 > 0 leaves / -deltaX4 > 0 leaves). Closes `lpIneqStatement_114` shape.
Generated whole-file by `emit_wave838.py`. Trust: no axiom/sorry/admit/native_decide.
-/
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Align838
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_00
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_01
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_02
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_03
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_04
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_05
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_06
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_07
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_08
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_09
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_10
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_11
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_12
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_13
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_14
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_15
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_16
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_17
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_18
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_19
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_20
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_21
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_22
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_23
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_24
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_25
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_26
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_27
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_28
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_29
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh838_30

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace LP829Res

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6.LP829Family

set_option autoImplicit false
set_option maxHeartbeats 4000000

def rootBoxRes838 : BoxN 6 :=
  (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6)

def topTree838 : PosTreeN 6 res838Pred :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 0 ⟨(113 : Int), 49⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 1 ⟨(113 : Int), 49⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 2 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 4 ⟨(113 : Int), 49⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_00.sub_0_pos))
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 5 ⟨(113 : Int), 49⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩] : BoxN 6) (Sh838_00.sub_1_pos))
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 3 ⟨(637 : Int), 199⟩
              (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 0 ⟨(213 : Int), 99⟩
                (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 1 ⟨(213 : Int), 99⟩
                  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_00.sub_2_pos))
                  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 2 ⟨(213 : Int), 99⟩
                    (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_00.sub_3_pos))
                    (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_01.sub_4_pos))))
                (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_01.sub_5_pos)))
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(637 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_01.sub_6_pos)))))
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 4 ⟨(113 : Int), 49⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 5 ⟨(113 : Int), 49⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] : BoxN 6) (Sh838_02.sub_7_pos))
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 3 ⟨(637 : Int), 199⟩
              (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 0 ⟨(213 : Int), 99⟩
                (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 1 ⟨(213 : Int), 99⟩
                  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_02.sub_8_pos))
                  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_03.sub_9_pos)))
                (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_03.sub_10_pos)))
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_03.sub_11_pos))))
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 5 ⟨(113 : Int), 49⟩
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩] : BoxN 6) 3 ⟨(637 : Int), 199⟩
              (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩] : BoxN 6) 0 ⟨(213 : Int), 99⟩
                (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩] : BoxN 6) (Sh838_04.sub_12_pos))
                (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩] : BoxN 6) (Sh838_04.sub_13_pos)))
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩] : BoxN 6) (Sh838_04.sub_14_pos)))
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 3 ⟨(637 : Int), 199⟩
              (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 0 ⟨(213 : Int), 99⟩
                (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 1 ⟨(213 : Int), 99⟩
                  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 2 ⟨(239 : Int), 99⟩
                    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 4 ⟨(239 : Int), 99⟩
                      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_05.sub_15_pos))
                      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 5 ⟨(239 : Int), 99⟩
                        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩] : BoxN 6) (Sh838_05.sub_16_pos))
                        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 3 ⟨(1239 : Int), 399⟩
                          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(1239 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 0 ⟨(413 : Int), 199⟩
                            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(1239 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_06.sub_17_pos))
                            (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(1239 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_06.sub_18_pos)))
                          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(1239 : Int), 399⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_06.sub_19_pos)))))
                    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 4 ⟨(239 : Int), 99⟩
                      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_07.sub_20_pos))
                      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 5 ⟨(239 : Int), 99⟩
                        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩] : BoxN 6) (Sh838_07.sub_21_pos))
                        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 3 ⟨(1239 : Int), 399⟩
                          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(1239 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_08.sub_22_pos))
                          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(1239 : Int), 399⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_08.sub_23_pos))))))
                  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 2 ⟨(239 : Int), 99⟩
                    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 4 ⟨(239 : Int), 99⟩
                      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_09.sub_24_pos))
                      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_09.sub_25_pos)))
                    (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_10.sub_26_pos))))
                (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 1 ⟨(213 : Int), 99⟩
                  (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 2 ⟨(239 : Int), 99⟩
                    (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_10.sub_27_pos))
                    (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_11.sub_28_pos)))
                  (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_12.sub_29_pos))))
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_12.sub_30_pos))))))
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 2 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 4 ⟨(113 : Int), 49⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 5 ⟨(113 : Int), 49⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] : BoxN 6) (Sh838_13.sub_31_pos))
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 3 ⟨(637 : Int), 199⟩
              (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 0 ⟨(213 : Int), 99⟩
                (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_13.sub_32_pos))
                (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_13.sub_33_pos)))
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(637 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_13.sub_34_pos))))
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 5 ⟨(113 : Int), 49⟩
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩] : BoxN 6) 3 ⟨(637 : Int), 199⟩
              (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩] : BoxN 6) 0 ⟨(213 : Int), 99⟩
                (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩] : BoxN 6) 1 ⟨(239 : Int), 99⟩
                  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩] : BoxN 6) (Sh838_14.sub_35_pos))
                  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩] : BoxN 6) (Sh838_14.sub_36_pos)))
                (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩] : BoxN 6) (Sh838_15.sub_37_pos)))
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(637 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩] : BoxN 6) (Sh838_15.sub_38_pos)))
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 3 ⟨(637 : Int), 199⟩
              (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 0 ⟨(213 : Int), 99⟩
                (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 1 ⟨(239 : Int), 99⟩
                  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 2 ⟨(213 : Int), 99⟩
                    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 4 ⟨(239 : Int), 99⟩
                      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_15.sub_39_pos))
                      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 5 ⟨(239 : Int), 99⟩
                        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩] : BoxN 6) (Sh838_15.sub_40_pos))
                        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 3 ⟨(1239 : Int), 399⟩
                          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1239 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 0 ⟨(413 : Int), 199⟩
                            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1239 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_16.sub_41_pos))
                            (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1239 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_16.sub_42_pos)))
                          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1239 : Int), 399⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_16.sub_43_pos)))))
                    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 4 ⟨(239 : Int), 99⟩
                      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_17.sub_44_pos))
                      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_17.sub_45_pos))))
                  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 2 ⟨(213 : Int), 99⟩
                    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 4 ⟨(239 : Int), 99⟩
                      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_18.sub_46_pos))
                      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 5 ⟨(239 : Int), 99⟩
                        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩] : BoxN 6) (Sh838_18.sub_47_pos))
                        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 3 ⟨(1239 : Int), 399⟩
                          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(1239 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_19.sub_48_pos))
                          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1239 : Int), 399⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_19.sub_49_pos)))))
                    (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_20.sub_50_pos))))
                (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 1 ⟨(239 : Int), 99⟩
                  (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_20.sub_51_pos))
                  (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 2 ⟨(213 : Int), 99⟩
                    (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_21.sub_52_pos))
                    (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_21.sub_53_pos)))))
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(637 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_22.sub_54_pos)))))
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 4 ⟨(113 : Int), 49⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_22.sub_55_pos))
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 5 ⟨(113 : Int), 49⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩] : BoxN 6) (Sh838_23.sub_56_pos))
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 3 ⟨(637 : Int), 199⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_24.sub_57_pos))
              (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 0 ⟨(213 : Int), 99⟩
                (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_25.sub_58_pos))
                (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_26.sub_59_pos))))))))
    (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 1 ⟨(113 : Int), 49⟩
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 2 ⟨(113 : Int), 49⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_26.sub_60_pos))
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 4 ⟨(113 : Int), 49⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_26.sub_61_pos))
          (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 5 ⟨(113 : Int), 49⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩] : BoxN 6) (Sh838_26.sub_62_pos))
            (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 3 ⟨(637 : Int), 199⟩
              (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 0 ⟨(239 : Int), 99⟩
                (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_27.sub_63_pos))
                (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_27.sub_64_pos)))
              (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_27.sub_65_pos))))))
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 2 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 4 ⟨(113 : Int), 49⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_28.sub_66_pos))
          (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 5 ⟨(113 : Int), 49⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩] : BoxN 6) (Sh838_28.sub_67_pos))
            (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 3 ⟨(637 : Int), 199⟩
              (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 0 ⟨(239 : Int), 99⟩
                (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_28.sub_68_pos))
                (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_29.sub_69_pos)))
              (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(637 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_29.sub_70_pos)))))
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 4 ⟨(113 : Int), 49⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_29.sub_71_pos))
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh838_30.sub_72_pos))))))

theorem topTree838_covers : topTree838.coversB = true := by decide +kernel

theorem main838_pos : ∀ x, rootBoxRes838.mem x → res838Pred x :=
  fun _ hx => PosTreeN.covers_point topTree838 topTree838_covers hx

/-! ## Box membership helper -/

theorem mem_rootBoxRes838 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : (301 : ℝ) / 100 ≤ y4 ∧ y4 ≤ 84 / 25)
    (h5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 63 / 25) :
    rootBoxRes838.mem ![y1, y2, y3, y4, y5, y6] := by
  intro i
  fin_cases i
  · simp only [rootBoxRes838, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one]; norm_num; exact h1
  · simp only [rootBoxRes838, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one]; norm_num; exact h2
  · simp only [rootBoxRes838, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one]; norm_num; exact h3
  · simp only [rootBoxRes838, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one]; norm_num; exact h4
  · simp only [rootBoxRes838, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one]; norm_num; exact h5
  · simp only [rootBoxRes838, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one]; norm_num; exact h6

/-! ## Statement bridge for the statement shape of `lpIneqStatement_114` (`8384429938`) -/

/-- Local copy of the `delta234X X0 4 4` composition (Assembly-side `delta234X` is not
importable from Text; definitionally identical). -/
noncomputable def res838D234 (a1 a2 a3 a4 a5 a6 : ℝ) : ℝ :=
  deltaX (((2 : ℝ) * h0) ^ (2 : ℕ)) a2 a3 a4 4 4

theorem lp838_proved :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      ((2 : ℝ) ≤ y1 ∧ y1 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y2 ∧ y2 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y3 ∧ y3 ≤ ((2 : ℝ) * h0)) →
      ((3.01 : ℝ) ≤ y4 ∧ y4 ≤ (3.36 : ℝ)) →
      ((2 : ℝ) ≤ y5 ∧ y5 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y6 ∧ y6 ≤ ((2 : ℝ) * h0)) →
      (((yOfX res838D234 y1 y2 y3 y4 y5 y6) > (98 : ℝ)) ∨
        ((delta4Y y1 y2 y3 y4 y5 y6) < (0 : ℝ))) := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith [h1.2, h2h0]⟩
  have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith [h2.2, h2h0]⟩
  have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith [h3.2, h2h0]⟩
  have hb4 : (301 : ℝ) / 100 ≤ y4 ∧ y4 ≤ 84 / 25 := by norm_num at h4 ⊢; exact h4
  have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ 63 / 25 := ⟨h5.1, by linarith [h5.2, h2h0]⟩
  have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith [h6.2, h2h0]⟩
  have hm6 := mem_rootBoxRes838 hb1 hb2 hb3 hb4 hb5 hb6
  have hT := main838_pos ![y1, y2, y3, y4, y5, y6] hm6
  rcases hT with hA | hB
  · left
    have hAeq : res838TargetA ![y1, y2, y3, y4, y5, y6] =
        deltaX (3969 / 625) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 - 98 := by
      simp only [res838TargetA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.head_cons, deltaX]
      try norm_num
      try ring
    rw [hAeq] at hA
    have h234 : yOfX res838D234 y1 y2 y3 y4 y5 y6
        = deltaX (3969 / 625) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 := by
      simp only [yOfX, res838D234, h2h0]
      try norm_num
    rw [h234]
    linarith
  · right
    have hBeq : res838TargetB ![y1, y2, y3, y4, y5, y6] =
        -(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) := by
      simp only [res838TargetB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.head_cons, deltaX4]
      try norm_num
      try ring
    rw [hBeq] at hB
    have hd4 : delta4Y y1 y2 y3 y4 y5 y6 =
        deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := rfl
    rw [hd4]
    linarith

#print axioms lp838_proved

end LP829Res
end NLI6
end Kepler.Text.TaylorSecond
