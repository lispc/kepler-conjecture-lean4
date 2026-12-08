/-
Kepler.Text.TaylorSecond.NLI6.LP829Family.Root829 — lane `lp-829-wave1-close-w2` (2026-12-09).
End-to-end assembly for LP #99 (`8293089898`): combines all 24 main Branch-S shards
(1,113 leaves) + 4 prerequisites (x4lb 168 + P3d 17 + den2 36 + den3 22 = 243 leaves;
total 1,356 certified leaves) with `StmtBridge829.bank_bridge_099` into `lp829_proved`.
Generated whole-file by `emit_all_829.py`. Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.LP829Family.StmtBridge829
import Kepler.Text.TaylorSecond.NLI6.LP829Family.PrereqX4lb
import Kepler.Text.TaylorSecond.NLI6.LP829Family.PrereqP3d
import Kepler.Text.TaylorSecond.NLI6.LP829Family.PrereqDen2
import Kepler.Text.TaylorSecond.NLI6.LP829Family.PrereqDen3
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard00
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard01
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard02
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard03
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard04
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard05
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard06
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard07
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard08
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard09
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard10
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard11
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard12
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard13
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard14
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard15
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard16
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard17
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard18
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard19
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard20
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard21
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard22
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Shard23

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace LP829Family

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)

set_option autoImplicit false

def topTreeMain : PosTreeN 5 (fun x => 0 < targetMain829 x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(691 : Int), 199⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 0 ⟨(113 : Int), 49⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(113 : Int), 49⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(1293 : Int), 399⟩
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 4 ⟨(113 : Int), 49⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(113 : Int), 49⟩] : BoxN 5) Shard00.sub_0_pos)
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard01.sub_1_pos))
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1293 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard02.sub_2_pos))
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(1293 : Int), 399⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(1293 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard03.sub_3_pos)
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard04.sub_4_pos)))
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(113 : Int), 49⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard05.sub_5_pos)
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard06.sub_6_pos)))
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(113 : Int), 49⟩
          (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(1293 : Int), 399⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard07.sub_7_pos)
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1293 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard08.sub_8_pos))
          (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(1293 : Int), 399⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(1293 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard09.sub_9_pos)
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(1293 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard10.sub_10_pos)))
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard11.sub_11_pos)))
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 0 ⟨(113 : Int), 49⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(1471 : Int), 399⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(1471 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(113 : Int), 49⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1471 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard12.sub_12_pos)
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(1471 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard13.sub_13_pos))
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1471 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 0 ⟨(213 : Int), 99⟩
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1471 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(213 : Int), 99⟩
              (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1471 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(3031 : Int), 799⟩
                (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1471 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(3031 : Int), 799⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard13.sub_14_pos)
                (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3031 : Int), 799⟩, ⟨(2 : Int), 0⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard14.sub_15_pos))
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(1471 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard15.sub_16_pos))
            (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1471 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard16.sub_17_pos)))
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(113 : Int), 49⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(1471 : Int), 399⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(1471 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard17.sub_18_pos)
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(1471 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard18.sub_19_pos))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard19.sub_20_pos)))
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(1471 : Int), 399⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(1471 : Int), 399⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard20.sub_21_pos)
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1471 : Int), 399⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard21.sub_22_pos))
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(113 : Int), 49⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard22.sub_23_pos)
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) Shard23.sub_24_pos)))))

theorem topTreeMain_covers : topTreeMain.coversB = true := by decide +kernel

theorem main829_pos : ∀ x, rootBox5D.mem x → 0 < targetMain829 x :=
  fun _ hx => PosTreeN.covers_point topTreeMain topTreeMain_covers hx

/-- Full `[2, 2*h0]^4 × [3.01, 3.9] × [2, 2*h0]` discharge of `lpIneqStatement_099` (`8293089898`). -/
theorem lp829_proved :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      ((2 : ℝ) ≤ y1 ∧ y1 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y2 ∧ y2 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y3 ∧ y3 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y4 ∧ y4 ≤ ((2 : ℝ) * h0)) →
      ((3.01 : ℝ) ≤ y5 ∧ y5 ≤ (3.9 : ℝ)) →
      ((2 : ℝ) ≤ y6 ∧ y6 ≤ ((2 : ℝ) * h0)) →
      ((((4 : ℝ) * (yOfX x1DeltaX y1 y2 y3 y4 y5 y6)) < ((0.833 : ℝ) * (yOfX delta4SquaredX y1 y2 y3 y4 y5 y6))) ∨
        ((taum y1 y2 y3 y4 y5 y6) > (-(0.026 : ℝ)))) :=
  bank_bridge_099 main829_pos PrereqX4lb.x4lb_pos
    PrereqDen2.den2_pos PrereqDen3.den3_pos
    PrereqP3d.corner0_pos PrereqP3d.corner1_pos PrereqP3d.corner2_pos PrereqP3d.corner3_pos
    PrereqP3d.corner4_pos PrereqP3d.corner5_pos PrereqP3d.corner6_pos PrereqP3d.corner7_pos

#print axioms topTreeMain_covers
#print axioms main829_pos
#print axioms lp829_proved

end LP829Family
end NLI6
end Kepler.Text.TaylorSecond
