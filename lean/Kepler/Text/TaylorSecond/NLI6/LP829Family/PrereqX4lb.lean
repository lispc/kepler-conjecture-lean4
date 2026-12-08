/-
Kepler.Text.TaylorSecond.NLI6.LP829Family.PrereqX4lb — lane `lp-829-wave1-close-w2` (2026-12-09).
Prereq 1 root assembly (`x4*(0.833) > 2`, 168 leaves across 2 polynomial shards).
Generated whole-file by `emit_all_829.py`. Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.LP829Family.PrereqX4lb00
import Kepler.Text.TaylorSecond.NLI6.LP829Family.PrereqX4lb01

namespace Kepler.Text.TaylorSecond.NLI6.LP829Family.PrereqX4lb
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6.LP829Family
set_option autoImplicit false

def topTree : PosTreeN 5 (fun x => 0 < targetX4lb829 x) :=
  (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 3 ⟨(691 : Int), 199⟩
    (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 1 ⟨(113 : Int), 49⟩
      (PosTreeN.node (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) 0 ⟨(113 : Int), 49⟩
        (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) PrereqX4lb00.sub_0_pos)
        (PosTreeN.leaf (BoxN.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) PrereqX4lb00.sub_1_pos))
      (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(691 : Int), 199⟩, ⟨(63 : Int), 24⟩] : BoxN 5) PrereqX4lb01.sub_2_pos))
    (PosTreeN.leaf (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(691 : Int), 199⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5) PrereqX4lb01.sub_3_pos))
theorem topTree_covers : topTree.coversB = true := by decide +kernel
theorem x4lb_pos : ∀ x, rootBox5D.mem x → 0 < targetX4lb829 x :=
  fun _ hx => PosTreeN.covers_point topTree topTree_covers hx
#print axioms x4lb_pos
end Kepler.Text.TaylorSecond.NLI6.LP829Family.PrereqX4lb
