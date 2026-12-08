/-
Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDerivShard02 — lane `tsk-wkguesb-2d-close-w1`
(2026-12-09).  6D derivative-Q certificate shard 02: 0 certified leaves + 1 tau2-pruned tile(s); global-tree subtree (strict-left).
Generated whole-file by `emit_shards.py`; cover data from scout lane
`tsk-wkguesb-2d-mono-scout-w1` (WKGUESB-2D-GO), re-verified leaf-by-leaf
through the packed K2 mirror before emission.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDerivCommon
import Mathlib.Data.Fin.VecNotation

namespace Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDerivShard02

open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6.Wkg2D

set_option autoImplicit false
set_option maxRecDepth 20000

private theorem leafP0 (x : Fin 6 → ℝ) (hx : ((⟨![⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]⟩ : BoxS 6)).memS ![true, false, false, false, false, false] x) : WkgGoal6 x :=
  pruneMk6 (⟨![⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]⟩ : BoxS 6) ![true, false, false, false, false, false] (by decide +kernel) x hx

def shardBox : BoxS 6 := (⟨![⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]⟩ : BoxS 6)

def shardShi : Fin 6 → Bool := ![true, false, false, false, false, false]

def shardTree : PosTreeS 6 (fun x => WkgGoal6 x) :=
  (PosTreeS.leaf (⟨![⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]⟩ : BoxS 6) ![true, false, false, false, false, false] (pruneMk6 (⟨![⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]⟩ : BoxS 6) ![true, false, false, false, false, false] (by decide +kernel)))

theorem shard_covers : shardTree.coversB = true := by decide +kernel

theorem shard_pos (x : Fin 6 → ℝ)
    (hx : shardTree.box.memS shardTree.shi x) : WkgGoal6 x :=
  PosTreeS.covers_point shardTree shard_covers hx

#print axioms shard_pos

end Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDerivShard02
