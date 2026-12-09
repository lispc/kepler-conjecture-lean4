/-
Kepler.Text.TaylorSecond.NLI6.LP829Family.Root640 — lane `lp-829-wave23-close-w1` (2026-12-09).
End-to-end assembly for LP #101 (`6404645741`): combines 24 shards
(1076 certified leaves) + shared `PrereqX4lb`/`PrereqP3d` + `StmtBridgeSib.bank_bridge_101` into `lp640_proved`.
Generated whole-file by `emit_wave23.py`. Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.LP829Family.StmtBridgeSib
import Kepler.Text.TaylorSecond.NLI6.LP829Family.PrereqX4lb
import Kepler.Text.TaylorSecond.NLI6.LP829Family.PrereqP3d
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_00
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_01
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_02
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_03
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_04
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_05
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_06
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_07
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_08
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_09
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_10
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_11
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_12
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_13
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_14
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_15
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_16
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_17
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_18
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_19
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_20
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_21
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_22
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S640_23

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace LP829Family

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)

set_option autoImplicit false

def topTree_640 : PosTreeN 5 ok640 :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(691 : Int), 199⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 0 ⟨(113 : Int), 49⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(113 : Int), 49⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(1293 : Int), 399⟩
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 4 ⟨(113 : Int), 49⟩
              (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(113 : Int), 49⟩] : BoxN 5) 0 ⟨(213 : Int), 99⟩
                (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(113 : Int), 49⟩] : BoxN 5) S640_00.sub_0_pos)
                (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(113 : Int), 49⟩] : BoxN 5) S640_01.sub_1_pos))
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S640_01.sub_2_pos))
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1293 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S640_02.sub_3_pos))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S640_03.sub_4_pos))
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(113 : Int), 49⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(1293 : Int), 399⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(1293 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S640_04.sub_5_pos)
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S640_05.sub_6_pos))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S640_06.sub_7_pos)))
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(113 : Int), 49⟩
          (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(1293 : Int), 399⟩
            (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 4 ⟨(113 : Int), 49⟩
              (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(113 : Int), 49⟩] : BoxN 5) 0 ⟨(239 : Int), 99⟩
                (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(113 : Int), 49⟩] : BoxN 5) 1 ⟨(213 : Int), 99⟩
                  (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(113 : Int), 49⟩] : BoxN 5) S640_07.sub_8_pos)
                  (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(113 : Int), 49⟩] : BoxN 5) S640_08.sub_9_pos))
                (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(113 : Int), 49⟩] : BoxN 5) S640_09.sub_10_pos))
              (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S640_10.sub_11_pos))
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1293 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S640_10.sub_12_pos))
          (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(1293 : Int), 399⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(1293 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S640_11.sub_13_pos)
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S640_12.sub_14_pos)))
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S640_13.sub_15_pos)))
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 0 ⟨(113 : Int), 49⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(1471 : Int), 399⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(1471 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(113 : Int), 49⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1471 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S640_14.sub_16_pos)
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(1471 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S640_15.sub_17_pos))
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1471 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 0 ⟨(213 : Int), 99⟩
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1471 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(213 : Int), 99⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1471 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S640_16.sub_18_pos)
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(1471 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S640_17.sub_19_pos))
            (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1471 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S640_18.sub_20_pos)))
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(1471 : Int), 399⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(1471 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S640_19.sub_21_pos)
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(1471 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S640_20.sub_22_pos)))
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(1471 : Int), 399⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(1471 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S640_21.sub_23_pos)
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1471 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S640_22.sub_24_pos))
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S640_23.sub_25_pos))))

theorem topTree_640_covers : topTree_640.coversB = true := by decide +kernel

theorem main640_pos : ∀ x, rootBox5D.mem x → ok640 x :=
  fun _ hx => PosTreeN.covers_point topTree_640 topTree_640_covers hx

/-- Full `[2, 2*h0]^4 × [3.01, 3.9] × [2, 2*h0]` discharge of `lpIneqStatement_101` (`6404645741`). -/
theorem lp640_proved :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      ((2 : ℝ) ≤ y1 ∧ y1 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y2 ∧ y2 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y3 ∧ y3 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y4 ∧ y4 ≤ ((2 : ℝ) * h0)) →
      ((3.01 : ℝ) ≤ y5 ∧ y5 ≤ (3.9 : ℝ)) →
      ((2 : ℝ) ≤ y6 ∧ y6 ≤ ((2 : ℝ) * h0)) →
      ((((4 : ℝ) * (yOfX x1DeltaX y1 y2 y3 y4 y5 y6)) < ((1.914 : ℝ) * (yOfX delta4SquaredX y1 y2 y3 y4 y5 y6))) ∨
        ((taum y1 y2 y3 y4 y5 y6) > (0.155 : ℝ))) :=
  bank_bridge_101 main640_pos PrereqX4lb.x4lb_pos
    PrereqP3d.corner0_pos PrereqP3d.corner1_pos PrereqP3d.corner2_pos PrereqP3d.corner3_pos
    PrereqP3d.corner4_pos PrereqP3d.corner5_pos PrereqP3d.corner6_pos PrereqP3d.corner7_pos

#print axioms topTree_640_covers
#print axioms main640_pos
#print axioms lp640_proved

end LP829Family
end NLI6
end Kepler.Text.TaylorSecond
