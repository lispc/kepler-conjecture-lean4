/-
Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D.FRoot — lane `lp350-routeB-w1` (2026-12-10).
Step 3 F4D assembly: 268 F + 9 P + 19 pruned across 7 shards.
Trust: standard three only; zero new axioms.
-/
import Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D.FCommon
import Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D.Shard00
import Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D.Shard01
import Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D.Shard02
import Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D.Shard03
import Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D.Shard04
import Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D.Shard05
import Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D.Shard06

namespace Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6 (Box6 PosTree6)
open Kepler.Text.TaylorSecond.NLI6.Taum350B (targetFun4D deltaPinX wingDom)
set_option autoImplicit false

def rootBox : Box6 where
  lo := ![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]
  hi := ![⟨(4 : Int), 0⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(90601 : Int), 9999⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩]

def topTree : PosTree6 (fun x => wingDom x → res350Pred x) :=
  PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(4 : Int), 0⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(90601 : Int), 9999⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩]⟩ : Box6) 1 ⟨(6469 : Int), 1249⟩
    (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(90601 : Int), 9999⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩]⟩ : Box6) 2 ⟨(6469 : Int), 1249⟩
    (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(90601 : Int), 9999⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩]⟩ : Box6) 4 ⟨(6469 : Int), 1249⟩
    (PosTree6.leaf Shard00.shardBox Shard00.shard_pos)
    (PosTree6.leaf Shard01.shardBox Shard01.shard_pos))
    (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(90601 : Int), 9999⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩]⟩ : Box6) 4 ⟨(6469 : Int), 1249⟩
    (PosTree6.leaf Shard02.shardBox Shard02.shard_pos)
    (PosTree6.leaf Shard03.shardBox Shard03.shard_pos)))
    (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(4 : Int), 0⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(90601 : Int), 9999⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩]⟩ : Box6) 2 ⟨(6469 : Int), 1249⟩
    (PosTree6.leaf Shard04.shardBox Shard04.shard_pos)
    (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(4 : Int), 0⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(90601 : Int), 9999⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩]⟩ : Box6) 4 ⟨(6469 : Int), 1249⟩
    (PosTree6.leaf Shard05.shardBox Shard05.shard_pos)
    (PosTree6.leaf Shard06.shardBox Shard06.shard_pos)))

theorem topTree_covers : topTree.coversB = true := by decide +kernel

theorem hleaf_wing (x : Fin 6 → ℝ) (hx : rootBox.mem x) (hd : wingDom x) : res350Pred x :=
  PosTree6.covers_point topTree topTree_covers hx hd

#print axioms hleaf_wing
end Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D
