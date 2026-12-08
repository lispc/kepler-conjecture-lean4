/-
Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgBase2DShard00 — lane `tsk-wkguesb-2d-close-w1`
(2026-12-09).  2D base-face certificate shard 00: 3 certified leaves + 2 y1<y4-pruned tile(s).
Generated whole-file by `emit_shards.py`; cover data from scout lane
`tsk-wkguesb-2d-mono-scout-w1` (WKGUESB-2D-GO), re-verified leaf-by-leaf
through the packed K2 mirror before emission.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgBase2DCommon
import Mathlib.Data.Fin.VecNotation

namespace Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgBase2DShard00

open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6.Wkg2D

set_option autoImplicit false
set_option maxRecDepth 20000

private theorem leafL0 (x : Fin 2 → ℝ) (hx : ((⟨![⟨(6627 : Int), 2499⟩, ⟨(6627 : Int), 2499⟩], ![⟨(6738017 : Int), 2499999⟩, ⟨(6738017 : Int), 2499999⟩]⟩ : BoxS 2)).memS ![true, true] x) : WkgGoal2 x :=
  Or.inl (leafQ2 ![⟨(6627 : Int), 2499⟩, ⟨(6627 : Int), 2499⟩] ![⟨(6738017 : Int), 2499999⟩, ⟨(6738017 : Int), 2499999⟩] ![⟨(13365017 : Int), 4999999⟩, ⟨(13365017 : Int), 4999999⟩] ![⟨(111017 : Int), 4999999⟩, ⟨(111017 : Int), 4999999⟩] ⟨(9452091782929 : Int), 999999999999⟩ ⟨(945209178293 : Int), 99999999999⟩ ⟨(4465269947903 : Int), 499999999999⟩ ⟨(2486583189279 : Int), 249999999999⟩ (by decide +kernel) (by decide +kernel) x (BoxS.mem_of_memS hx))
private theorem leafL1 (x : Fin 2 → ℝ) (hx : ((⟨![⟨(6738017 : Int), 2499999⟩, ⟨(6627 : Int), 2499⟩], ![⟨(3424517 : Int), 1249999⟩, ⟨(6738017 : Int), 2499999⟩]⟩ : BoxS 2)).memS ![true, true] x) : WkgGoal2 x :=
  Or.inl (leafQ2 ![⟨(6738017 : Int), 2499999⟩, ⟨(6627 : Int), 2499⟩] ![⟨(3424517 : Int), 1249999⟩, ⟨(6738017 : Int), 2499999⟩] ![⟨(13587051 : Int), 4999999⟩, ⟨(13365017 : Int), 4999999⟩] ![⟨(111017 : Int), 4999999⟩, ⟨(111017 : Int), 4999999⟩] ⟨(69748630621 : Int), 7812499999⟩ ⟨(8927824719489 : Int), 999999999999⟩ ⟨(8321449817257 : Int), 999999999999⟩ ⟨(9495555875391 : Int), 999999999999⟩ (by decide +kernel) (by decide +kernel) x (BoxS.mem_of_memS hx))
private theorem leafL2 (x : Fin 2 → ℝ) (hx : ((⟨![⟨(6738017 : Int), 2499999⟩, ⟨(6738017 : Int), 2499999⟩], ![⟨(3424517 : Int), 1249999⟩, ⟨(3424517 : Int), 1249999⟩]⟩ : BoxS 2)).memS ![true, true] x) : WkgGoal2 x :=
  Or.inl (leafQ2 ![⟨(6738017 : Int), 2499999⟩, ⟨(6738017 : Int), 2499999⟩] ![⟨(3424517 : Int), 1249999⟩, ⟨(3424517 : Int), 1249999⟩] ![⟨(13587051 : Int), 4999999⟩, ⟨(13587051 : Int), 4999999⟩] ![⟨(111017 : Int), 4999999⟩, ⟨(111017 : Int), 4999999⟩] ⟨(8326111518459 : Int), 999999999999⟩ ⟨(416305575923 : Int), 49999999999⟩ ⟨(7612636176177 : Int), 999999999999⟩ ⟨(1122887158211 : Int), 124999999999⟩ (by decide +kernel) (by decide +kernel) x (BoxS.mem_of_memS hx))
private theorem leafP0 (x : Fin 2 → ℝ) (hx : ((⟨![⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩], ![⟨(6738017 : Int), 2499999⟩, ⟨(3424517 : Int), 1249999⟩]⟩ : BoxS 2)).memS ![true, true] x) : WkgGoal2 x :=
  pruneMk2 (⟨![⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩], ![⟨(6738017 : Int), 2499999⟩, ⟨(3424517 : Int), 1249999⟩]⟩ : BoxS 2) ![true, true] (by decide +kernel) x hx
private theorem leafP1 (x : Fin 2 → ℝ) (hx : ((⟨![⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩], ![⟨(3424517 : Int), 1249999⟩, ⟨(1767767 : Int), 624999⟩]⟩ : BoxS 2)).memS ![true, false] x) : WkgGoal2 x :=
  pruneMk2 (⟨![⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩], ![⟨(3424517 : Int), 1249999⟩, ⟨(1767767 : Int), 624999⟩]⟩ : BoxS 2) ![true, false] (by decide +kernel) x hx

def shardBox : BoxS 2 := (⟨![⟨(6627 : Int), 2499⟩, ⟨(6627 : Int), 2499⟩], ![⟨(3424517 : Int), 1249999⟩, ⟨(1767767 : Int), 624999⟩]⟩ : BoxS 2)

def shardShi : Fin 2 → Bool := ![true, false]

def shardTree : PosTreeS 2 (fun x => WkgGoal2 x) :=
  (PosTreeS.node (⟨![⟨(6627 : Int), 2499⟩, ⟨(6627 : Int), 2499⟩], ![⟨(3424517 : Int), 1249999⟩, ⟨(1767767 : Int), 624999⟩]⟩ : BoxS 2) ![true, false] 1 ⟨(3424517 : Int), 1249999⟩
    (PosTreeS.node (⟨![⟨(6627 : Int), 2499⟩, ⟨(6627 : Int), 2499⟩], ![⟨(3424517 : Int), 1249999⟩, ⟨(3424517 : Int), 1249999⟩]⟩ : BoxS 2) ![true, true] 0 ⟨(6738017 : Int), 2499999⟩
      (PosTreeS.node (⟨![⟨(6627 : Int), 2499⟩, ⟨(6627 : Int), 2499⟩], ![⟨(6738017 : Int), 2499999⟩, ⟨(3424517 : Int), 1249999⟩]⟩ : BoxS 2) ![true, true] 1 ⟨(6738017 : Int), 2499999⟩
        (PosTreeS.leaf (⟨![⟨(6627 : Int), 2499⟩, ⟨(6627 : Int), 2499⟩], ![⟨(6738017 : Int), 2499999⟩, ⟨(6738017 : Int), 2499999⟩]⟩ : BoxS 2) ![true, true] (leafL0))
        (PosTreeS.leaf (⟨![⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩], ![⟨(6738017 : Int), 2499999⟩, ⟨(3424517 : Int), 1249999⟩]⟩ : BoxS 2) ![true, true] (pruneMk2 (⟨![⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩], ![⟨(6738017 : Int), 2499999⟩, ⟨(3424517 : Int), 1249999⟩]⟩ : BoxS 2) ![true, true] (by decide +kernel))))
      (PosTreeS.node (⟨![⟨(6738017 : Int), 2499999⟩, ⟨(6627 : Int), 2499⟩], ![⟨(3424517 : Int), 1249999⟩, ⟨(3424517 : Int), 1249999⟩]⟩ : BoxS 2) ![true, true] 1 ⟨(6738017 : Int), 2499999⟩
        (PosTreeS.leaf (⟨![⟨(6738017 : Int), 2499999⟩, ⟨(6627 : Int), 2499⟩], ![⟨(3424517 : Int), 1249999⟩, ⟨(6738017 : Int), 2499999⟩]⟩ : BoxS 2) ![true, true] (leafL1))
        (PosTreeS.leaf (⟨![⟨(6738017 : Int), 2499999⟩, ⟨(6738017 : Int), 2499999⟩], ![⟨(3424517 : Int), 1249999⟩, ⟨(3424517 : Int), 1249999⟩]⟩ : BoxS 2) ![true, true] (leafL2))))
    (PosTreeS.leaf (⟨![⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩], ![⟨(3424517 : Int), 1249999⟩, ⟨(1767767 : Int), 624999⟩]⟩ : BoxS 2) ![true, false] (pruneMk2 (⟨![⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩], ![⟨(3424517 : Int), 1249999⟩, ⟨(1767767 : Int), 624999⟩]⟩ : BoxS 2) ![true, false] (by decide +kernel))))

theorem shard_covers : shardTree.coversB = true := by decide +kernel

theorem shard_pos (x : Fin 2 → ℝ)
    (hx : shardTree.box.memS shardTree.shi x) : WkgGoal2 x :=
  PosTreeS.covers_point shardTree shard_covers hx

#print axioms shard_pos

end Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgBase2DShard00
