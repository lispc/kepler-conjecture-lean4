/-
Kepler.Text.TaylorSecond.NLI6.LP829Res.Root607res — lane `lp-v10-residual-w1` (2026-12-09).
End-to-end assembly for LP #115 (`6078657299`): tree A (main cert) + tree B (sign cert)
+ discriminant identity + quadratic monotonicity. Closes the statement shape of
`lpIneqStatement_115` (`6078657299`).
Generated whole-file by `emit_wave607.py`. Trust: no axiom/sorry/admit/native_decide.
-/
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Align607
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh607A_00
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh607A_01
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh607A_02
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh607A_03
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh607A_04
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh607A_05
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh607A_06
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh607A_07
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh607A_08
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh607A_09
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh607A_10
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh607A_11
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh607A_12
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh607A_13
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh607A_14
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Sh607B_00

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace LP829Res

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6.LP829Family

set_option autoImplicit false
set_option maxHeartbeats 4000000

def rootBoxRes607 : BoxN 5 :=
  (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5)

/-! ## Tree assemblies -/

def topTree607A : PosTreeN 5 (fun x => 0 < res607TargetA x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 0 ⟨(113 : Int), 49⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(113 : Int), 49⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(113 : Int), 49⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh607A_00.sub_0_pos))
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(113 : Int), 49⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh607A_01.sub_1_pos))
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 4 ⟨(113 : Int), 49⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩] : BoxN 5) (Sh607A_01.sub_2_pos))
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh607A_02.sub_3_pos)))))
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(113 : Int), 49⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(113 : Int), 49⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh607A_03.sub_4_pos))
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 4 ⟨(113 : Int), 49⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩] : BoxN 5) (Sh607A_03.sub_5_pos))
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh607A_04.sub_6_pos))))
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(113 : Int), 49⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 4 ⟨(113 : Int), 49⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] : BoxN 5) (Sh607A_04.sub_7_pos))
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh607A_05.sub_8_pos)))
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 4 ⟨(113 : Int), 49⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩] : BoxN 5) (Sh607A_06.sub_9_pos))
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 0 ⟨(213 : Int), 99⟩
              (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(239 : Int), 99⟩
                (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh607A_07.sub_10_pos))
                (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(239 : Int), 99⟩
                  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh607A_07.sub_11_pos))
                  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(239 : Int), 99⟩
                    (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh607A_08.sub_12_pos))
                    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 4 ⟨(239 : Int), 99⟩
                      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩] : BoxN 5) (Sh607A_08.sub_13_pos))
                      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 0 ⟨(413 : Int), 199⟩
                        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh607A_09.sub_14_pos))
                        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh607A_09.sub_15_pos)))))))
              (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(239 : Int), 99⟩
                (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh607A_10.sub_16_pos))
                (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh607A_10.sub_17_pos))))))))
    (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(113 : Int), 49⟩
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(113 : Int), 49⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh607A_11.sub_18_pos))
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh607A_11.sub_19_pos)))
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 2 ⟨(113 : Int), 49⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh607A_12.sub_20_pos))
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(113 : Int), 49⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh607A_13.sub_21_pos))
          (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 4 ⟨(113 : Int), 49⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩] : BoxN 5) (Sh607A_13.sub_22_pos))
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh607A_14.sub_23_pos)))))))

theorem topTree607A_covers : topTree607A.coversB = true := by decide +kernel

theorem mainA607_pos : ∀ x, rootBoxRes607.mem x → 0 < res607TargetA x :=
  fun _ hx => PosTreeN.covers_point topTree607A topTree607A_covers hx

def topTree607B : PosTreeN 5 (fun x => 0 < res607TargetB x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) (Sh607B_00.sub_0_pos))

theorem topTree607B_covers : topTree607B.coversB = true := by decide +kernel

theorem mainB607_pos : ∀ x, rootBoxRes607.mem x → 0 < res607TargetB x :=
  fun _ hx => PosTreeN.covers_point topTree607B topTree607B_covers hx

/-! ## Box membership helper -/

theorem mem_rootBoxRes607 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ 63 / 25) (h5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ 63 / 25)
    (h6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 63 / 25) :
    rootBoxRes607.mem ![y1, y2, y3, y5, y6] := by
  intro i
  fin_cases i <;> simp only [rootBoxRes607, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num <;>
    first | exact h1 | exact h2 | exact h3 | exact h5 | exact h6

/-! ## Statement bridge for the statement shape of `lpIneqStatement_115` (`6078657299`) -/

theorem lp607_proved :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      ((2 : ℝ) ≤ y1 ∧ y1 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y2 ∧ y2 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y3 ∧ y3 ≤ ((2 : ℝ) * h0)) →
      ((3.36 : ℝ) ≤ y4 ∧ y4 ≤ ((4 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y5 ∧ y5 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y6 ∧ y6 ≤ ((2 : ℝ) * h0)) →
      ((((4 : ℝ) * (yOfX x1DeltaX y1 y2 y3 y4 y5 y6)) <
          ((396.09 : ℝ) * (yOfX delta4SquaredX y1 y2 y3 y4 y5 y6))) ∨
        ((deltaY y1 y2 y3 y4 y5 y6) < (0 : ℝ))) := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have h336 : (336 : ℝ) / 100 = (3.36 : ℝ) := by norm_num
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith [h1.2, h2h0]⟩
  have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith [h2.2, h2h0]⟩
  have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith [h3.2, h2h0]⟩
  have hb4 : (336 : ℝ) / 100 ≤ y4 ∧ y4 ≤ ((4 : ℝ) * h0) :=
    ⟨by linarith [h4.1, h336], h4.2⟩
  have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ 63 / 25 := ⟨h5.1, by linarith [h5.2, h2h0]⟩
  have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith [h6.2, h2h0]⟩
  by_cases hA : ((4 : ℝ) * (yOfX x1DeltaX y1 y2 y3 y4 y5 y6) <
      ((396.09 : ℝ) * (yOfX delta4SquaredX y1 y2 y3 y4 y5 y6)))
  · exact Or.inl hA
  · exfalso
    push_neg at hA
    have hx1d : yOfX x1DeltaX y1 y2 y3 y4 y5 y6 =
        (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := rfl
    have hd4sq : yOfX delta4SquaredX y1 y2 y3 y4 y5 y6 =
        deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) ^ 2 := rfl
    rw [hx1d, hd4sq] at hA
    set d4 : ℝ := deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) with hd4f
    set U : ℝ := upsX (y1 * y1) (y2 * y2) (y6 * y6) * upsX (y1 * y1) (y3 * y3) (y5 * y5) with hUf
    set b : ℝ := 2 * (y1 * y1) * (28224 / 2500) -
      (-(y2 * y2) * (y3 * y3) + (y2 * y2) * (y5 * y5) + (y3 * y3) * (y6 * y6)
        - (y5 * y5) * (y6 * y6) + (y1 * y1) * (-(y1 * y1) + (y2 * y2) + (y3 * y3)
          + (y5 * y5) + (y6 * y6))) with hbf
    have hTAeq : res607TargetA ![y1, y2, y3, y5, y6] =
        (39709 / 100 : ℝ) * b * b - U := by
      simp only [res607TargetA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.head_cons, hbf, hUf, upsX]
      norm_num
      all_goals ring
    have hBeq : res607TargetB ![y1, y2, y3, y5, y6] = b := by
      simp only [res607TargetB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.head_cons, hbf, upsX]
      norm_num
      all_goals ring
    have hm5 := mem_rootBoxRes607 hb1 hb2 hb3 hb5 hb6
    have hTA := mainA607_pos ![y1, y2, y3, y5, y6] hm5
    have hTB := mainB607_pos ![y1, y2, y3, y5, y6] hm5
    rw [hTAeq] at hTA
    rw [hBeq] at hTB
    have hb0 : (0 : ℝ) < b := hTB
    have hx1nn : (0 : ℝ) ≤ y1 * y1 := by nlinarith [hb1.1]
    have hx4ge : (28224 : ℝ) / 2500 ≤ y4 * y4 := by nlinarith [hb4.1]
    have hbleq : b ≤ -d4 := by
      rw [hbf, hd4f]
      simp only [deltaX4]
      nlinarith [hx1nn, hx4ge]
    have hsq : b * b ≤ d4 * d4 := by nlinarith [hb0, hbleq]
    have hdisc : (4 : ℝ) * (y1 * y1 * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
        (y5 * y5) (y6 * y6)) + d4 ^ 2 = U := by
      rw [hd4f, hUf]
      simp only [deltaX, deltaX4, upsX]
      ring
    have h397 : (397.09 : ℝ) * d4 ^ 2 ≤ U := by
      have h1 : (396.09 : ℝ) * d4 ^ 2 ≤ (4 : ℝ)
          * (y1 * y1 * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
            (y6 * y6)) := hA
      linarith [h1, hdisc]
    linarith

#print axioms lp607_proved

end LP829Res
end NLI6
end Kepler.Text.TaylorSecond
