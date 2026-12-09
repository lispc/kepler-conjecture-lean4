/-
Kepler.Text.TaylorSecond.NLI6.LP829Family.Root251 — lane `lp-829-wave23-close-w1` (2026-12-09).
End-to-end assembly for LP #100 (`2513405547`): combines 17 shards
(773 certified leaves) + shared `PrereqX4lb`/`PrereqP3d` + `StmtBridgeSib.bank_bridge_100` into `lp251_proved`.
Generated whole-file by `emit_wave23.py`. Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.LP829Family.StmtBridgeSib
import Kepler.Text.TaylorSecond.NLI6.LP829Family.PrereqX4lb
import Kepler.Text.TaylorSecond.NLI6.LP829Family.PrereqP3d
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S251_00
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S251_01
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S251_02
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S251_03
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S251_04
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S251_05
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S251_06
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S251_07
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S251_08
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S251_09
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S251_10
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S251_11
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S251_12
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S251_13
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S251_14
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S251_15
import Kepler.Text.TaylorSecond.NLI6.LP829Family.S251_16

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace LP829Family

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)

set_option autoImplicit false

def topTree_251 : PosTreeN 5 (fun x => 0 < targetMainSib .s251 x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(691 : Int), 199⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 0 ⟨(113 : Int), 49⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(113 : Int), 49⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(1293 : Int), 399⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S251_00.sub_0_pos)
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1293 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S251_01.sub_1_pos))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S251_02.sub_2_pos))
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(113 : Int), 49⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(1293 : Int), 399⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(1293 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S251_03.sub_3_pos)
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S251_04.sub_4_pos))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S251_04.sub_5_pos)))
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(113 : Int), 49⟩
          (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(1293 : Int), 399⟩
            (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 4 ⟨(113 : Int), 49⟩
              (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(113 : Int), 49⟩] : BoxN 5) 0 ⟨(239 : Int), 99⟩
                (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(113 : Int), 49⟩] : BoxN 5) S251_05.sub_6_pos)
                (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(113 : Int), 49⟩] : BoxN 5) S251_06.sub_7_pos))
              (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S251_07.sub_8_pos))
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1293 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S251_07.sub_9_pos))
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S251_08.sub_10_pos))
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(113 : Int), 49⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S251_09.sub_11_pos)
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S251_10.sub_12_pos))))
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 0 ⟨(113 : Int), 49⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(1471 : Int), 399⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(1471 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S251_11.sub_13_pos)
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1471 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 0 ⟨(213 : Int), 99⟩
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1471 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(213 : Int), 99⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1471 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S251_12.sub_14_pos)
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(1471 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S251_13.sub_15_pos))
            (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1471 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S251_13.sub_16_pos)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S251_14.sub_17_pos))
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(113 : Int), 49⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S251_15.sub_18_pos)
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) S251_16.sub_19_pos))))

theorem topTree_251_covers : topTree_251.coversB = true := by decide +kernel

theorem main251_pos : ∀ x, rootBox5D.mem x → 0 < targetMainSib .s251 x :=
  fun _ hx => PosTreeN.covers_point topTree_251 topTree_251_covers hx

/-- Full `[2, 2*h0]^4 × [3.01, 3.9] × [2, 2*h0]` discharge of `lpIneqStatement_100` (`2513405547`). -/
theorem lp251_proved :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      ((2 : ℝ) ≤ y1 ∧ y1 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y2 ∧ y2 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y3 ∧ y3 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y4 ∧ y4 ≤ ((2 : ℝ) * h0)) →
      ((3.01 : ℝ) ≤ y5 ∧ y5 ≤ (3.9 : ℝ)) →
      ((2 : ℝ) ≤ y6 ∧ y6 ≤ ((2 : ℝ) * h0)) →
      ((((4 : ℝ) * (yOfX x1DeltaX y1 y2 y3 y4 y5 y6)) < ((6.8158 : ℝ) * (yOfX delta4SquaredX y1 y2 y3 y4 y5 y6))) ∨
        ((taum y1 y2 y3 y4 y5 y6) > (0.316 : ℝ))) :=
  bank_bridge_100 main251_pos PrereqX4lb.x4lb_pos
    PrereqP3d.corner0_pos PrereqP3d.corner1_pos PrereqP3d.corner2_pos PrereqP3d.corner3_pos
    PrereqP3d.corner4_pos PrereqP3d.corner5_pos PrereqP3d.corner6_pos PrereqP3d.corner7_pos

#print axioms topTree_251_covers
#print axioms main251_pos
#print axioms lp251_proved

end LP829Family
end NLI6
end Kepler.Text.TaylorSecond
