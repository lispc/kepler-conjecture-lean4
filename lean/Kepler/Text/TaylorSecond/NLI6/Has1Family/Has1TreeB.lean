/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1TreeB — lane
`t11-has1-wave0-mono-and-111-w1` (2026-12-09).  Piece-B cover: 469 leaves, guillotine tree over 4D box, main-or-euler disjunction.
Generated whole-file by `emit_111.py`; every leaf re-verified through the
bit-exact packed K2 mirror (2^-96, allow_tag12=False) before emission.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1LeavesB00
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1LeavesB01
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1LeavesB02
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1LeavesB03
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1LeavesB04
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1LeavesB05
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1LeavesB06
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1LeavesB07

namespace Kepler.Text.TaylorSecond.NLI6.Has1Family

open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero)
open Kepler.Text.TaylorSecond.NLI6.LP829Family
open Kepler.Text.TaylorCert.Packed

set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 8000000

def rootBox111B : BoxN 4 :=
  BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩]

def treeBc0 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 1 ⟨(413 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 3 ⟨(3003 : Int), 799⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3003 : Int), 799⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB00.leafB0 x hx)))
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3003 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3003 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB00.leafB1 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3003 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB00.leafB2 x hx)))
          )
        )
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 3 ⟨(3003 : Int), 799⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(3003 : Int), 799⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB00.leafB3 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3003 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB00.leafB4 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 3 ⟨(3003 : Int), 799⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3003 : Int), 799⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB00.leafB5 x hx)))
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3003 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3003 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB00.leafB6 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3003 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB00.leafB7 x hx)))
          )
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB8 x hx)))
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 1 ⟨(413 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 3 ⟨(3003 : Int), 799⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3003 : Int), 799⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB00.leafB9 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3003 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB00.leafB10 x hx)))
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB11 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB12 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB13 x hx)))
      )
    )
  )

def treeBc1 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 1 ⟨(813 : Int), 399⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 3 ⟨(1227 : Int), 319⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(1227 : Int), 319⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB00.leafB14 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1227 : Int), 319⟩] ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB00.leafB15 x hx)))
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB16 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB17 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB18 x hx)))
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 1 ⟨(813 : Int), 399⟩
      (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB00.leafB19 x hx)))
      (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB00.leafB20 x hx)))
    )
  )

def treeBc2 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(813 : Int), 399⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4) 0 ⟨(1613 : Int), 799⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(1613 : Int), 799⟩, ⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
              (fun x hx => Or.inr (LeavesB00.leafE21 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(1613 : Int), 799⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB00.leafB22 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inr (LeavesB00.leafE23 x hx)))
        )
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB00.leafB24 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB00.leafB25 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB00.leafB26 x hx)))
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(1613 : Int), 799⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(1613 : Int), 799⟩, ⟨(413 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inr (LeavesB00.leafE27 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(1613 : Int), 799⟩, ⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB00.leafB28 x hx)))
          )
        )
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB00.leafB29 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB00.leafB30 x hx)))
        )
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(813 : Int), 399⟩
      (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
        (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB00.leafB31 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(413 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB00.leafB32 x hx)))
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB33 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
        (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB00.leafB34 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB00.leafB35 x hx)))
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB36 x hx)))
      )
    )
  )

def treeBc3 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
    treeBc1
    treeBc2)

def treeBc4 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB00.leafB37 x hx)))
      (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB00.leafB38 x hx)))
    )
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(813 : Int), 399⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(839 : Int), 399⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(839 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB00.leafB39 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(839 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB00.leafB40 x hx)))
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB41 x hx)))
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB00.leafB42 x hx)))
    )
  )

def treeBc5 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
    treeBc3
    treeBc4)

def treeBc6 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 1 ⟨(839 : Int), 399⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(839 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(839 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB43 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(839 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB44 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(839 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(839 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB45 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(839 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB46 x hx)))
      )
    )
    (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
      (fun x hx => Or.inl (LeavesB00.leafB47 x hx)))
  )

def treeBc7 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(839 : Int), 399⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(839 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(839 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(839 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB00.leafB48 x hx)))
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(839 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(1613 : Int), 799⟩
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(1613 : Int), 799⟩, ⟨(839 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(333 : Int), 159⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(1613 : Int), 799⟩, ⟨(333 : Int), 159⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB00.leafB49 x hx)))
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(333 : Int), 159⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(1613 : Int), 799⟩, ⟨(839 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB00.leafB50 x hx)))
            )
            (PosTreeN.leaf (BoxN.mk ![⟨(1613 : Int), 799⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(839 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB00.leafB51 x hx)))
          )
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(839 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB52 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(839 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(839 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(839 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB00.leafB53 x hx)))
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(839 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(1613 : Int), 799⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(839 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(1613 : Int), 799⟩, ⟨(213 : Int), 99⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB00.leafB54 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(1613 : Int), 799⟩, ⟨(839 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB00.leafB55 x hx)))
          )
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(839 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB56 x hx)))
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(839 : Int), 399⟩
      (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(839 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(839 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB57 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(839 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB58 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(839 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(839 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB59 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(839 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB60 x hx)))
      )
    )
  )

def treeBc8 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
    treeBc6
    treeBc7)

def treeBc9 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
    (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
      (fun x hx => Or.inl (LeavesB00.leafB61 x hx)))
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(839 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(839 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB62 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(839 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB00.leafB63 x hx)))
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB01.leafB64 x hx)))
    )
  )

def treeBc10 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
    treeBc8
    treeBc9)

def treeBc11 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(413 : Int), 199⟩
    treeBc5
    treeBc10)

def treeBc12 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(413 : Int), 199⟩
    (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
        (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 0 ⟨(839 : Int), 399⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(839 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB01.leafB65 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(839 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB01.leafB66 x hx)))
        )
        (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(839 : Int), 399⟩
          (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(813 : Int), 399⟩
            (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB01.leafB67 x hx)))
              (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB01.leafB68 x hx)))
            )
            (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB01.leafB69 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(839 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB01.leafB70 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB01.leafB71 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB01.leafB72 x hx)))
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB01.leafB73 x hx)))
        (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(839 : Int), 399⟩
          (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(839 : Int), 399⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(839 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB01.leafB74 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(839 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB01.leafB75 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(839 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB01.leafB76 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB01.leafB77 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB01.leafB78 x hx)))
      )
    )
  )

def treeBc13 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
    treeBc11
    treeBc12)

def treeBc14 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
    treeBc0
    treeBc13)

def treeBc15 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 1 ⟨(413 : Int), 199⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB01.leafB79 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB01.leafB80 x hx)))
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB01.leafB81 x hx)))
    )
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(413 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(439 : Int), 199⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB01.leafB82 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB01.leafB83 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB01.leafB84 x hx)))
        )
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(439 : Int), 199⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB01.leafB85 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB01.leafB86 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB01.leafB87 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(413 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(439 : Int), 199⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB01.leafB88 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB01.leafB89 x hx)))
        )
        (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(439 : Int), 199⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB01.leafB90 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB01.leafB91 x hx)))
        )
      )
    )
  )

def treeBc16 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(213 : Int), 99⟩
    treeBc14
    treeBc15)

def treeBc17 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 1 ⟨(439 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 3 ⟨(3003 : Int), 799⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3003 : Int), 799⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB01.leafB92 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3003 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB01.leafB93 x hx)))
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB01.leafB94 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 3 ⟨(3003 : Int), 799⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(3003 : Int), 799⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB01.leafB95 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3003 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB01.leafB96 x hx)))
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB01.leafB97 x hx)))
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 1 ⟨(439 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB01.leafB98 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB01.leafB99 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB01.leafB100 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB01.leafB101 x hx)))
      )
    )
  )

def treeBc18 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 1 ⟨(173 : Int), 79⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(173 : Int), 79⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB01.leafB102 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(173 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB01.leafB103 x hx)))
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB01.leafB104 x hx)))
    )
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(173 : Int), 79⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(173 : Int), 79⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(173 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(173 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB01.leafB105 x hx)))
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(173 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(1613 : Int), 799⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(1613 : Int), 799⟩, ⟨(173 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB01.leafB106 x hx)))
              (PosTreeN.leaf (BoxN.mk ![⟨(1613 : Int), 799⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(173 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB01.leafB107 x hx)))
            )
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(173 : Int), 79⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB01.leafB108 x hx)))
        )
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(173 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(173 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(439 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(173 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(439 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB01.leafB109 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(173 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(439 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB01.leafB110 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(173 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB01.leafB111 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(173 : Int), 79⟩
        (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(173 : Int), 79⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(173 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB01.leafB112 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(173 : Int), 79⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB01.leafB113 x hx)))
        )
        (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(173 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(173 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB01.leafB114 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(173 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB01.leafB115 x hx)))
        )
      )
    )
  )

def treeBc19 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
    (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
      (fun x hx => Or.inl (LeavesB01.leafB116 x hx)))
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB01.leafB117 x hx)))
      (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB01.leafB118 x hx)))
    )
  )

def treeBc20 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
    treeBc18
    treeBc19)

def treeBc21 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB01.leafB119 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB01.leafB120 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(891 : Int), 399⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(891 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(891 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(891 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB01.leafB121 x hx)))
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(891 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB01.leafB122 x hx)))
            )
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(891 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB01.leafB123 x hx)))
          )
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(891 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(891 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(891 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB01.leafB124 x hx)))
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(891 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB01.leafB125 x hx)))
            )
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(891 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB01.leafB126 x hx)))
          )
        )
        (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(891 : Int), 399⟩
          (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(891 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(891 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB01.leafB127 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(439 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(891 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB02.leafB128 x hx)))
          )
          (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(891 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(891 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB02.leafB129 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(891 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB02.leafB130 x hx)))
          )
        )
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB02.leafB131 x hx)))
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB02.leafB132 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB02.leafB133 x hx)))
      )
    )
  )

def treeBc22 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(439 : Int), 199⟩
    treeBc20
    treeBc21)

def treeBc23 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(439 : Int), 199⟩
    (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB02.leafB134 x hx)))
        (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(839 : Int), 399⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB135 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(839 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB136 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB02.leafB137 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB02.leafB138 x hx)))
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB02.leafB139 x hx)))
        (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(839 : Int), 399⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB140 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(839 : Int), 399⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB141 x hx)))
        )
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB02.leafB142 x hx)))
    )
  )

def treeBc24 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
    treeBc22
    treeBc23)

def treeBc25 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
    treeBc17
    treeBc24)

def treeBc26 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 1 ⟨(439 : Int), 199⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB02.leafB143 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB02.leafB144 x hx)))
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB02.leafB145 x hx)))
    )
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(439 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(439 : Int), 199⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB02.leafB146 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB02.leafB147 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB148 x hx)))
        )
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(439 : Int), 199⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB149 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB150 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(439 : Int), 199⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB02.leafB151 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB02.leafB152 x hx)))
      )
    )
  )

def treeBc27 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(213 : Int), 99⟩
    treeBc25
    treeBc26)

def treeBc28 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(213 : Int), 99⟩
    treeBc16
    treeBc27)

def treeBc29 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
    (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 0 ⟨(439 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 1 ⟨(413 : Int), 199⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB02.leafB153 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB02.leafB154 x hx)))
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB02.leafB155 x hx)))
    )
    (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(439 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(413 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
          (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB02.leafB156 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB02.leafB157 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB158 x hx)))
        )
        (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
          (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB02.leafB159 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB02.leafB160 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB161 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(413 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB162 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB163 x hx)))
        )
        (PosTreeN.node (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB164 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB165 x hx)))
        )
      )
    )
  )

def treeBc30 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
    (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 0 ⟨(439 : Int), 199⟩
      (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB02.leafB166 x hx)))
      (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB02.leafB167 x hx)))
    )
    (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(439 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(413 : Int), 199⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB02.leafB168 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB02.leafB169 x hx)))
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB02.leafB170 x hx)))
    )
  )

def treeBc31 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(213 : Int), 99⟩
    treeBc29
    treeBc30)

def treeBc32 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(213 : Int), 99⟩
    (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
      (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 0 ⟨(439 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 1 ⟨(439 : Int), 199⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB171 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB172 x hx)))
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB02.leafB173 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(439 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(439 : Int), 199⟩
          (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
            (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB02.leafB174 x hx)))
              (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB02.leafB175 x hx)))
            )
            (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB02.leafB176 x hx)))
          )
          (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB02.leafB177 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB02.leafB178 x hx)))
          )
        )
        (PosTreeN.node (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(439 : Int), 199⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB179 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB180 x hx)))
        )
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
      (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB02.leafB181 x hx)))
      (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(439 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(439 : Int), 199⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB182 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB183 x hx)))
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB02.leafB184 x hx)))
      )
    )
  )

def treeBc33 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(213 : Int), 99⟩
    treeBc31
    treeBc32)

def treeBc34 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(213 : Int), 99⟩
    treeBc28
    treeBc33)

def treeBc35 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(213 : Int), 99⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(239 : Int), 99⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB185 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB186 x hx)))
        )
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(413 : Int), 199⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB02.leafB187 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB02.leafB188 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB02.leafB189 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB02.leafB190 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB02.leafB191 x hx)))
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(239 : Int), 99⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB192 x hx)))
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(439 : Int), 199⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB03.leafB193 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB03.leafB194 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB03.leafB195 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB196 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB197 x hx)))
      )
    )
  )

def treeBc36 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(213 : Int), 99⟩
    (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(239 : Int), 99⟩
      (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB198 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB199 x hx)))
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB03.leafB200 x hx)))
    )
    (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(239 : Int), 99⟩
      (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB201 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB202 x hx)))
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB03.leafB203 x hx)))
    )
  )

def treeBc37 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(213 : Int), 99⟩
    treeBc35
    treeBc36)

def treeBc38 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(113 : Int), 49⟩
    treeBc34
    treeBc37)

def treeBc39 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 1 ⟨(93 : Int), 39⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 3 ⟨(3003 : Int), 799⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(3003 : Int), 799⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB03.leafB204 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(3003 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB03.leafB205 x hx)))
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB206 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 3 ⟨(3003 : Int), 799⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3003 : Int), 799⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB03.leafB207 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(3003 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB03.leafB208 x hx)))
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB209 x hx)))
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 1 ⟨(93 : Int), 39⟩
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB210 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB211 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB212 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB213 x hx)))
      )
    )
  )

def treeBc40 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB214 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB215 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(917 : Int), 399⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(917 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(917 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(917 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB03.leafB216 x hx)))
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(917 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB03.leafB217 x hx)))
            )
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(917 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB03.leafB218 x hx)))
          )
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(917 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(917 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(93 : Int), 39⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(917 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(93 : Int), 39⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB03.leafB219 x hx)))
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(917 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(93 : Int), 39⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB03.leafB220 x hx)))
            )
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(917 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB03.leafB221 x hx)))
          )
        )
        (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(917 : Int), 399⟩
          (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(917 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(917 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB03.leafB222 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(917 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB03.leafB223 x hx)))
          )
          (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(917 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(917 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB03.leafB224 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(917 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB03.leafB225 x hx)))
          )
        )
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB03.leafB226 x hx)))
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB227 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB228 x hx)))
      )
    )
  )

def treeBc41 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 1 ⟨(943 : Int), 399⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(943 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB03.leafB229 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(943 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB03.leafB230 x hx)))
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB231 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(943 : Int), 399⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(943 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(943 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(943 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB03.leafB232 x hx)))
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(943 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB03.leafB233 x hx)))
            )
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(943 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB03.leafB234 x hx)))
          )
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(943 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(943 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(239 : Int), 99⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(943 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(239 : Int), 99⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB03.leafB235 x hx)))
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(943 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(239 : Int), 99⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB03.leafB236 x hx)))
            )
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(943 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB03.leafB237 x hx)))
          )
        )
        (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(943 : Int), 399⟩
          (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(943 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(943 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB03.leafB238 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(93 : Int), 39⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(943 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB03.leafB239 x hx)))
          )
          (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(943 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(943 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB03.leafB240 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(943 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB03.leafB241 x hx)))
          )
        )
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB03.leafB242 x hx)))
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB243 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB244 x hx)))
      )
    )
  )

def treeBc42 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(93 : Int), 39⟩
    treeBc40
    treeBc41)

def treeBc43 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(93 : Int), 39⟩
    (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB245 x hx)))
        (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(839 : Int), 399⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB03.leafB246 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(839 : Int), 399⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB03.leafB247 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB248 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB249 x hx)))
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB250 x hx)))
        (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(839 : Int), 399⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB03.leafB251 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(839 : Int), 399⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB03.leafB252 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB253 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB254 x hx)))
      )
    )
  )

def treeBc44 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
    treeBc42
    treeBc43)

def treeBc45 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
    treeBc39
    treeBc44)

def treeBc46 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 1 ⟨(93 : Int), 39⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB03.leafB255 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB256 x hx)))
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB04.leafB257 x hx)))
    )
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(93 : Int), 39⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(439 : Int), 199⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(439 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(439 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB04.leafB258 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(439 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB04.leafB259 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB04.leafB260 x hx)))
        )
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(439 : Int), 199⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB04.leafB261 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB04.leafB262 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(439 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB04.leafB263 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(93 : Int), 39⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB264 x hx)))
        (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(439 : Int), 199⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB04.leafB265 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(439 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB04.leafB266 x hx)))
        )
      )
    )
  )

def treeBc47 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(213 : Int), 99⟩
    treeBc45
    treeBc46)

def treeBc48 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 1 ⟨(491 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 3 ⟨(3003 : Int), 799⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3003 : Int), 799⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB04.leafB267 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3003 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB04.leafB268 x hx)))
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB269 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 3 ⟨(3003 : Int), 799⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(3003 : Int), 799⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB04.leafB270 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3003 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB04.leafB271 x hx)))
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB272 x hx)))
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 1 ⟨(491 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB273 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB274 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB275 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB276 x hx)))
      )
    )
  )

def treeBc49 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 1 ⟨(969 : Int), 399⟩
      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(969 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB04.leafB277 x hx)))
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(969 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(969 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB278 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(969 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB279 x hx)))
      )
    )
    (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
      (fun x hx => Or.inl (LeavesB04.leafB280 x hx)))
  )

def treeBc50 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(969 : Int), 399⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(969 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(969 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(969 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB04.leafB281 x hx)))
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(969 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(1613 : Int), 799⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(1613 : Int), 799⟩, ⟨(969 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB04.leafB282 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(1613 : Int), 799⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(969 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB04.leafB283 x hx)))
          )
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(969 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB284 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(969 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(969 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(969 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB04.leafB285 x hx)))
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(969 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(1613 : Int), 799⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(969 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(1613 : Int), 799⟩, ⟨(491 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB04.leafB286 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(1613 : Int), 799⟩, ⟨(969 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB04.leafB287 x hx)))
          )
        )
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(969 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(969 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB04.leafB288 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(969 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB04.leafB289 x hx)))
        )
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(969 : Int), 399⟩
      (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(969 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(969 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB290 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(239 : Int), 99⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(969 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB291 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(969 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
        (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(969 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(969 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB04.leafB292 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(969 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB04.leafB293 x hx)))
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(969 : Int), 399⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB294 x hx)))
      )
    )
  )

def treeBc51 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
    treeBc49
    treeBc50)

def treeBc52 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
    (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
      (fun x hx => Or.inl (LeavesB04.leafB295 x hx)))
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(969 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(969 : Int), 399⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB296 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(969 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB297 x hx)))
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB04.leafB298 x hx)))
    )
  )

def treeBc53 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
    treeBc51
    treeBc52)

def treeBc54 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 1 ⟨(199 : Int), 79⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB299 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB300 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(199 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(199 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB301 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(199 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(1523 : Int), 399⟩] ![⟨(813 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB302 x hx)))
      )
    )
    (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
      (fun x hx => Or.inl (LeavesB04.leafB303 x hx)))
  )

def treeBc55 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(199 : Int), 79⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB304 x hx)))
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(1613 : Int), 799⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(1613 : Int), 799⟩, ⟨(199 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(1977 : Int), 799⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(1613 : Int), 799⟩, ⟨(1977 : Int), 799⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB04.leafB305 x hx)))
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(1977 : Int), 799⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(1613 : Int), 799⟩, ⟨(199 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(1613 : Int), 799⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(1977 : Int), 799⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(1613 : Int), 799⟩, ⟨(199 : Int), 79⟩, ⟨(1613 : Int), 799⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB04.leafB306 x hx)))
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(1977 : Int), 799⟩, ⟨(1613 : Int), 799⟩, ⟨(6221 : Int), 1599⟩] ![⟨(1613 : Int), 799⟩, ⟨(199 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB04.leafB307 x hx)))
            )
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(1613 : Int), 799⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB04.leafB308 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(413 : Int), 199⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB309 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB310 x hx)))
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(199 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(199 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(199 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB311 x hx)))
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(199 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(1613 : Int), 799⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(199 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(1613 : Int), 799⟩, ⟨(63 : Int), 24⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(2003 : Int), 799⟩
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(199 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(1613 : Int), 799⟩, ⟨(2003 : Int), 799⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(1613 : Int), 799⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(199 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(1613 : Int), 799⟩, ⟨(2003 : Int), 799⟩, ⟨(1613 : Int), 799⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB04.leafB312 x hx)))
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(199 : Int), 79⟩, ⟨(1613 : Int), 799⟩, ⟨(6221 : Int), 1599⟩] ![⟨(1613 : Int), 799⟩, ⟨(2003 : Int), 799⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB04.leafB313 x hx)))
            )
            (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2003 : Int), 799⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(1613 : Int), 799⟩, ⟨(63 : Int), 24⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(1613 : Int), 799⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2003 : Int), 799⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(1613 : Int), 799⟩, ⟨(63 : Int), 24⟩, ⟨(1613 : Int), 799⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB04.leafB314 x hx)))
              (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2003 : Int), 799⟩, ⟨(1613 : Int), 799⟩, ⟨(6221 : Int), 1599⟩] ![⟨(1613 : Int), 799⟩, ⟨(63 : Int), 24⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB04.leafB315 x hx)))
            )
          )
          (PosTreeN.node (BoxN.mk ![⟨(1613 : Int), 799⟩, ⟨(199 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(2003 : Int), 799⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(1613 : Int), 799⟩, ⟨(199 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(2003 : Int), 799⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB04.leafB316 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(1613 : Int), 799⟩, ⟨(2003 : Int), 799⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB04.leafB317 x hx)))
          )
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(199 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(199 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB318 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(199 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] ![⟨(813 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB04.leafB319 x hx)))
      )
    )
  )

def treeBc56 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(199 : Int), 79⟩
    (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(199 : Int), 79⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
      (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(199 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(199 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB05.leafB320 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(413 : Int), 199⟩, ⟨(199 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB05.leafB321 x hx)))
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(199 : Int), 79⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB05.leafB322 x hx)))
    )
    (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
      (PosTreeN.node (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(6221 : Int), 1599⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(813 : Int), 399⟩, ⟨(6221 : Int), 1599⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB05.leafB323 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(6221 : Int), 1599⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB05.leafB324 x hx)))
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB05.leafB325 x hx)))
    )
  )

def treeBc57 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
    treeBc55
    treeBc56)

def treeBc58 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
    treeBc54
    treeBc57)

def treeBc59 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
    (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
      (fun x hx => Or.inl (LeavesB05.leafB326 x hx)))
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(813 : Int), 399⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(199 : Int), 79⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(839 : Int), 399⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(839 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB05.leafB327 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(839 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB05.leafB328 x hx)))
        )
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(199 : Int), 79⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(839 : Int), 399⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(199 : Int), 79⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(839 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB05.leafB329 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(199 : Int), 79⟩, ⟨(839 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(813 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB05.leafB330 x hx)))
        )
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(813 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB05.leafB331 x hx)))
    )
  )

def treeBc60 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
    treeBc58
    treeBc59)

def treeBc61 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(491 : Int), 199⟩
    treeBc53
    treeBc60)

def treeBc62 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(491 : Int), 199⟩
    (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB05.leafB332 x hx)))
        (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(839 : Int), 399⟩
          (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(969 : Int), 399⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(969 : Int), 399⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB05.leafB333 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(969 : Int), 399⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB05.leafB334 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(839 : Int), 399⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB05.leafB335 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB05.leafB336 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB05.leafB337 x hx)))
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB05.leafB338 x hx)))
        (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(839 : Int), 399⟩
          (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(199 : Int), 79⟩
            (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB05.leafB339 x hx)))
              (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(199 : Int), 79⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB05.leafB340 x hx)))
            )
            (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(199 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(813 : Int), 399⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(199 : Int), 79⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(813 : Int), 399⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB05.leafB341 x hx)))
              (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(199 : Int), 79⟩, ⟨(813 : Int), 399⟩, ⟨(3089 : Int), 799⟩] ![⟨(839 : Int), 399⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB05.leafB342 x hx)))
            )
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(839 : Int), 399⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB05.leafB343 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB05.leafB344 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB05.leafB345 x hx)))
      )
    )
  )

def treeBc63 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
    treeBc61
    treeBc62)

def treeBc64 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
    treeBc48
    treeBc63)

def treeBc65 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 1 ⟨(491 : Int), 199⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB05.leafB346 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB05.leafB347 x hx)))
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB05.leafB348 x hx)))
    )
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(491 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(439 : Int), 199⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB05.leafB349 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB05.leafB350 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB05.leafB351 x hx)))
        )
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(439 : Int), 199⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(439 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(439 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB05.leafB352 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(3089 : Int), 799⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(439 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB05.leafB353 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB05.leafB354 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(491 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(439 : Int), 199⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB05.leafB355 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(439 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB05.leafB356 x hx)))
        )
        (PosTreeN.node (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(439 : Int), 199⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(439 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB05.leafB357 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(439 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB05.leafB358 x hx)))
        )
      )
    )
  )

def treeBc66 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(213 : Int), 99⟩
    treeBc64
    treeBc65)

def treeBc67 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(239 : Int), 99⟩
    treeBc47
    treeBc66)

def treeBc68 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(213 : Int), 99⟩
    (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
      (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 0 ⟨(439 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 1 ⟨(93 : Int), 39⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB05.leafB359 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB05.leafB360 x hx)))
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB05.leafB361 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(439 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(93 : Int), 39⟩
          (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
            (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB05.leafB362 x hx)))
              (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB05.leafB363 x hx)))
            )
            (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB05.leafB364 x hx)))
          )
          (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
            (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
              (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB05.leafB365 x hx)))
              (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
                (fun x hx => Or.inl (LeavesB05.leafB366 x hx)))
            )
            (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB05.leafB367 x hx)))
          )
        )
        (PosTreeN.node (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(93 : Int), 39⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB05.leafB368 x hx)))
          (PosTreeN.node (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB05.leafB369 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB05.leafB370 x hx)))
          )
        )
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
      (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB05.leafB371 x hx)))
      (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(439 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(93 : Int), 39⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB05.leafB372 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB05.leafB373 x hx)))
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB05.leafB374 x hx)))
      )
    )
  )

def treeBc69 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
    (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 0 ⟨(439 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 1 ⟨(491 : Int), 199⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB05.leafB375 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB05.leafB376 x hx)))
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB05.leafB377 x hx)))
    )
    (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(439 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(491 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
          (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB05.leafB378 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB05.leafB379 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB05.leafB380 x hx)))
        )
        (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
          (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(3089 : Int), 799⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(3089 : Int), 799⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB05.leafB381 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(3089 : Int), 799⟩] ![⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB05.leafB382 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB05.leafB383 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(491 : Int), 199⟩
        (PosTreeN.node (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB06.leafB384 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB06.leafB385 x hx)))
        )
        (PosTreeN.node (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(413 : Int), 199⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(413 : Int), 199⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB06.leafB386 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(413 : Int), 199⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB06.leafB387 x hx)))
        )
      )
    )
  )

def treeBc70 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
    (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 0 ⟨(439 : Int), 199⟩
      (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB06.leafB388 x hx)))
      (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB06.leafB389 x hx)))
    )
    (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(439 : Int), 199⟩
      (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(491 : Int), 199⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB390 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(439 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB391 x hx)))
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(439 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB06.leafB392 x hx)))
    )
  )

def treeBc71 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(213 : Int), 99⟩
    treeBc69
    treeBc70)

def treeBc72 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(239 : Int), 99⟩
    treeBc68
    treeBc71)

def treeBc73 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(213 : Int), 99⟩
    treeBc67
    treeBc72)

def treeBc74 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(239 : Int), 99⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(239 : Int), 99⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB393 x hx)))
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(93 : Int), 39⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB06.leafB394 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB06.leafB395 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB06.leafB396 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB397 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB398 x hx)))
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(239 : Int), 99⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB06.leafB399 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB06.leafB400 x hx)))
        )
        (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(413 : Int), 199⟩
          (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(491 : Int), 199⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(491 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB06.leafB401 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(491 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(413 : Int), 199⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB06.leafB402 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(413 : Int), 199⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB06.leafB403 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB404 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB405 x hx)))
      )
    )
  )

def treeBc75 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(239 : Int), 99⟩
    (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(239 : Int), 99⟩
      (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB406 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB407 x hx)))
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB06.leafB408 x hx)))
    )
    (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(239 : Int), 99⟩
      (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB409 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB410 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB411 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB412 x hx)))
      )
    )
  )

def treeBc76 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(213 : Int), 99⟩
    treeBc74
    treeBc75)

def treeBc77 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(113 : Int), 49⟩
    treeBc73
    treeBc76)

def treeBc78 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(113 : Int), 49⟩
    treeBc38
    treeBc77)

def treeBc79 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(213 : Int), 99⟩
    (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(213 : Int), 99⟩
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 0 ⟨(93 : Int), 39⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB06.leafB413 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB06.leafB414 x hx)))
        )
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(93 : Int), 39⟩
          (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(413 : Int), 199⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(93 : Int), 39⟩, ⟨(413 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB06.leafB415 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(413 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB06.leafB416 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB06.leafB417 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB418 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB419 x hx)))
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(213 : Int), 99⟩
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB420 x hx)))
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(93 : Int), 39⟩
          (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(439 : Int), 199⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(93 : Int), 39⟩, ⟨(439 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB06.leafB421 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(439 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB06.leafB422 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB06.leafB423 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB424 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB425 x hx)))
      )
    )
  )

def treeBc80 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(213 : Int), 99⟩
    (PosTreeN.node (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(213 : Int), 99⟩
      (PosTreeN.node (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB426 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB427 x hx)))
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB06.leafB428 x hx)))
    )
    (PosTreeN.node (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(213 : Int), 99⟩
      (PosTreeN.node (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB429 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB430 x hx)))
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB06.leafB431 x hx)))
    )
  )

def treeBc81 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(239 : Int), 99⟩
    treeBc79
    treeBc80)

def treeBc82 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(239 : Int), 99⟩
    (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(213 : Int), 99⟩
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(239 : Int), 99⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB432 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB433 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(239 : Int), 99⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB434 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB435 x hx)))
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(213 : Int), 99⟩
      (PosTreeN.node (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(239 : Int), 99⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB436 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(239 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB437 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(239 : Int), 99⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB438 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB439 x hx)))
      )
    )
  )

def treeBc83 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(113 : Int), 49⟩
    treeBc81
    treeBc82)

def treeBc84 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(239 : Int), 99⟩
    (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(213 : Int), 99⟩
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB440 x hx)))
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(93 : Int), 39⟩
          (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(93 : Int), 39⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(93 : Int), 39⟩, ⟨(93 : Int), 39⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB06.leafB441 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(93 : Int), 39⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB06.leafB442 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB06.leafB443 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB444 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB06.leafB445 x hx)))
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(213 : Int), 99⟩
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4) 0 ⟨(93 : Int), 39⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(93 : Int), 39⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB06.leafB446 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB06.leafB447 x hx)))
        )
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(93 : Int), 39⟩
          (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(93 : Int), 39⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(491 : Int), 199⟩
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(93 : Int), 39⟩, ⟨(491 : Int), 199⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB07.leafB448 x hx)))
            (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(491 : Int), 199⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(93 : Int), 39⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
              (fun x hx => Or.inl (LeavesB07.leafB449 x hx)))
          )
          (PosTreeN.leaf (BoxN.mk ![⟨(93 : Int), 39⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB07.leafB450 x hx)))
        )
      )
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB07.leafB451 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB07.leafB452 x hx)))
      )
    )
  )

def treeBc85 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(239 : Int), 99⟩
    (PosTreeN.node (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(213 : Int), 99⟩
      (PosTreeN.node (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB07.leafB453 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB07.leafB454 x hx)))
      )
      (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
        (fun x hx => Or.inl (LeavesB07.leafB455 x hx)))
    )
    (PosTreeN.node (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(213 : Int), 99⟩
      (PosTreeN.node (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB07.leafB456 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(1523 : Int), 399⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(213 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB07.leafB457 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB07.leafB458 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(1523 : Int), 399⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB07.leafB459 x hx)))
      )
    )
  )

def treeBc86 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(239 : Int), 99⟩
    treeBc84
    treeBc85)

def treeBc87 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 0 ⟨(239 : Int), 99⟩
    (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(239 : Int), 99⟩
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(239 : Int), 99⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB07.leafB460 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB07.leafB461 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(239 : Int), 99⟩
        (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 3 ⟨(1523 : Int), 399⟩
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(1523 : Int), 399⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB07.leafB462 x hx)))
          (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1523 : Int), 399⟩] ![⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
            (fun x hx => Or.inl (LeavesB07.leafB463 x hx)))
        )
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB07.leafB464 x hx)))
      )
    )
    (PosTreeN.node (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(239 : Int), 99⟩
      (PosTreeN.node (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(239 : Int), 99⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB07.leafB465 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(239 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB07.leafB466 x hx)))
      )
      (PosTreeN.node (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(239 : Int), 99⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(239 : Int), 99⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB07.leafB467 x hx)))
        (PosTreeN.leaf (BoxN.mk ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4)
          (fun x hx => Or.inl (LeavesB07.leafB468 x hx)))
      )
    )
  )

def treeBc88 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 2 ⟨(113 : Int), 49⟩
    treeBc86
    treeBc87)

def treeBc89 : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(37 : Int), 9⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(783 : Int), 199⟩] : BoxN 4) 1 ⟨(113 : Int), 49⟩
    treeBc83
    treeBc88)

def treeB : PosTreeN 4 (fun x => 0 < targetMainB x ∨ 0 < targetEulerB x) :=
  (PosTreeN.node rootBox111B 0 ⟨(113 : Int), 49⟩
    treeBc78
    treeBc89)

theorem treeB_covers : treeB.coversB = true := by decide +kernel

theorem treeB_box : treeB.box = rootBox111B := rfl

theorem coverB : ∀ x, rootBox111B.mem x → 0 < targetMainB x ∨ 0 < targetEulerB x :=
  fun x hx => PosTreeN.covers_point treeB treeB_covers (by rw [treeB_box]; exact hx)

#print axioms coverB

end Kepler.Text.TaylorSecond.NLI6.Has1Family
