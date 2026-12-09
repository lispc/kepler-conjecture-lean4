/-
Kepler.Text.TaylorSecond.NLI6.LP829Res.Root842res — lane `lp-v10-residual-w1` (2026-12-09).
End-to-end assembly for LP #105 (`8424429938`): two-condition 6D emptiness tree
(delta234-98 > 0 leaves / -deltaX4 > 0 leaves). Closes `lpIneqStatement_105` shape.
Generated whole-file by `emit_wave842.py`. Trust: no axiom/sorry/admit/native_decide.
-/
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Align842
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh842_00
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh842_01
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh842_02
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh842_03
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh842_04
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh842_05
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh842_06
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh842_07
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh842_08
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh842_09
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh842_10
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh842_11
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh842_12
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh842_13
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh842_14
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh842_15
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh842_16
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh842_17

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace LP829Res

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6.LP829Family

set_option autoImplicit false
set_option maxHeartbeats 4000000

def rootBoxRes842 : BoxN 6 :=
  (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(126 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6)

def topTree842 : PosTreeN 6 res842Pred :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(126 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 4 ⟨(447 : Int), 99⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(447 : Int), 99⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 4 ⟨(837 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 0 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 1 ⟨(113 : Int), 49⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 2 ⟨(113 : Int), 49⟩
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 3 ⟨(113 : Int), 49⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_00.sub_0_pos))
              (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 5 ⟨(113 : Int), 49⟩
                (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(113 : Int), 49⟩] : BoxN 6) (Sh842_00.sub_1_pos))
                (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 4 ⟨(1617 : Int), 399⟩
                  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(1617 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_01.sub_2_pos))
                  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(1617 : Int), 399⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_01.sub_3_pos)))))
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 3 ⟨(113 : Int), 49⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_02.sub_4_pos))
              (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 5 ⟨(113 : Int), 49⟩
                (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(113 : Int), 49⟩] : BoxN 6) (Sh842_02.sub_5_pos))
                (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 4 ⟨(1617 : Int), 399⟩
                  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(1617 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_03.sub_6_pos))
                  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1617 : Int), 399⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_03.sub_7_pos))))))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_04.sub_8_pos)))
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 1 ⟨(113 : Int), 49⟩
          (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 2 ⟨(113 : Int), 49⟩
            (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 3 ⟨(113 : Int), 49⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_04.sub_9_pos))
              (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 5 ⟨(113 : Int), 49⟩
                (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(113 : Int), 49⟩] : BoxN 6) (Sh842_05.sub_10_pos))
                (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 4 ⟨(1617 : Int), 399⟩
                  (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(1617 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 0 ⟨(239 : Int), 99⟩
                    (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(113 : Int), 49⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(1617 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_05.sub_11_pos))
                    (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(1617 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_06.sub_12_pos)))
                  (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(1617 : Int), 399⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_07.sub_13_pos)))))
            (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 3 ⟨(113 : Int), 49⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_07.sub_14_pos))
              (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 5 ⟨(113 : Int), 49⟩
                (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(113 : Int), 49⟩] : BoxN 6) (Sh842_07.sub_15_pos))
                (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 4 ⟨(1617 : Int), 399⟩
                  (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(1617 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_08.sub_16_pos))
                  (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1617 : Int), 399⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_08.sub_17_pos))))))
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(39 : Int), 9⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(837 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_09.sub_18_pos))))
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(837 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(447 : Int), 99⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 0 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(837 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(447 : Int), 99⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 1 ⟨(113 : Int), 49⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(837 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(447 : Int), 99⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 2 ⟨(113 : Int), 49⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(837 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(447 : Int), 99⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_10.sub_19_pos))
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(837 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(447 : Int), 99⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_11.sub_20_pos)))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(837 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(447 : Int), 99⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_12.sub_21_pos)))
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(837 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(447 : Int), 99⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 1 ⟨(113 : Int), 49⟩
          (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(837 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(447 : Int), 99⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 2 ⟨(113 : Int), 49⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(837 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(447 : Int), 99⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_12.sub_22_pos))
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(837 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(447 : Int), 99⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_13.sub_23_pos)))
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(837 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(447 : Int), 99⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_13.sub_24_pos)))))
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(447 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(126 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 4 ⟨(951 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(447 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(951 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 0 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(447 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(951 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 1 ⟨(113 : Int), 49⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(447 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(951 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_14.sub_25_pos))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(447 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(951 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_14.sub_26_pos)))
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(447 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(951 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 1 ⟨(113 : Int), 49⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(447 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(951 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_15.sub_27_pos))
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(447 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(951 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_15.sub_28_pos))))
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(951 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(126 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) 0 ⟨(113 : Int), 49⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(951 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(126 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_16.sub_29_pos))
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(951 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(126 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6) (Sh842_17.sub_30_pos)))))

theorem topTree842_covers : topTree842.coversB = true := by decide +kernel

theorem main842_pos : ∀ x, rootBoxRes842.mem x → res842Pred x :=
  fun _ hx => PosTreeN.covers_point topTree842 topTree842_covers hx

/-! ## Box membership helper -/

theorem mem_rootBoxRes842 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : (2 : ℝ) ≤ y4 ∧ y4 ≤ 63 / 25)
    (h5 : (39 : ℝ) / 10 ≤ y5 ∧ y5 ≤ 126 / 25) (h6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 63 / 25) :
    rootBoxRes842.mem ![y1, y2, y3, y4, y5, y6] := by
  intro i
  fin_cases i
  · simp only [rootBoxRes842, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one]; norm_num; exact h1
  · simp only [rootBoxRes842, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one]; norm_num; exact h2
  · simp only [rootBoxRes842, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one]; norm_num; exact h3
  · simp only [rootBoxRes842, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one]; norm_num; exact h4
  · simp only [rootBoxRes842, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one]; norm_num; exact h5
  · simp only [rootBoxRes842, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one]; norm_num; exact h6

/-! ## Statement bridge for the statement shape of `lpIneqStatement_105` (`8424429938`) -/

theorem lp842_proved :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      ((2 : ℝ) ≤ y1 ∧ y1 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y2 ∧ y2 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y3 ∧ y3 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y4 ∧ y4 ≤ ((2 : ℝ) * h0)) →
      ((3.9 : ℝ) ≤ y5 ∧ y5 ≤ ((4 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y6 ∧ y6 ≤ ((2 : ℝ) * h0)) →
      ((((4 : ℝ) * (yOfX x1DeltaX y1 y2 y3 y4 y5 y6)) <
          ((3.418 : ℝ) * (yOfX delta4SquaredX y1 y2 y3 y4 y5 y6))) ∨
        ((deltaY y1 y2 y3 y4 y5 y6) < (0 : ℝ))) := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith [h1.2, h2h0]⟩
  have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith [h2.2, h2h0]⟩
  have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith [h3.2, h2h0]⟩
  have hb4 : (2 : ℝ) ≤ y4 ∧ y4 ≤ 63 / 25 := ⟨h4.1, by linarith [h4.2, h2h0]⟩
  have h4h0 : (4 : ℝ) * h0 = 126 / 25 := by norm_num [h0]
  have hb5 : (39 : ℝ) / 10 ≤ y5 ∧ y5 ≤ 126 / 25 := ⟨by norm_num at h5 ⊢; exact h5.1, by linarith [h5.2, h4h0]⟩
  have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith [h6.2, h2h0]⟩
  have hm6 := mem_rootBoxRes842 hb1 hb2 hb3 hb4 hb5 hb6
  have hT := main842_pos ![y1, y2, y3, y4, y5, y6] hm6
  have hAeq : res842TargetA ![y1, y2, y3, y4, y5, y6] =
      (4418 / 1000 : ℝ) * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
          (y5 * y5) (y6 * y6) ^ 2
        - upsX (y1 * y1) (y2 * y2) (y6 * y6) * upsX (y1 * y1) (y3 * y3) (y5 * y5) := by
    simp only [res842TargetA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.head_cons, upsX, deltaX4]
    try norm_num
    try ring
  unfold res842Pred at hT
  rw [hAeq] at hT
  have hx1d : yOfX x1DeltaX y1 y2 y3 y4 y5 y6 =
      (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := rfl
  have hd4sq : yOfX delta4SquaredX y1 y2 y3 y4 y5 y6 =
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) ^ 2 := rfl
  rw [hx1d, hd4sq]
  have hdisc : (4 : ℝ) * (y1 * y1 * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
      (y5 * y5) (y6 * y6)) + deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
      (y5 * y5) (y6 * y6) ^ 2 = upsX (y1 * y1) (y2 * y2) (y6 * y6)
      * upsX (y1 * y1) (y3 * y3) (y5 * y5) := by
    simp only [upsX, deltaX, deltaX4]
    ring
  left
  linarith

#print axioms lp842_proved

end LP829Res
end NLI6
end Kepler.Text.TaylorSecond
