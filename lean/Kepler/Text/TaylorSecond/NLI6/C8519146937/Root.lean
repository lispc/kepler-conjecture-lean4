/-
Kepler.Text.TaylorSecond.NLI6.C8519146937.Root — lane `lp-batchA-close-w2` (2026-12-09).

End-to-end assembly for p2 / LP #87 (8519146937): all 287 certified leaves
(+ 27 wing-pruned leaves) across 8 shards via the top
PosTree6, exported as `hleaf_wing` on the exact QR rootBox (wing fundamental
domain). The y-space monotone chains live in the family StmtBridge.

Generated whole-file by `emit_shards.py`. Trust: standard three only; zero new axioms.
-/
import Kepler.Text.TaylorSecond.NLI6.C8519146937.Common
import Kepler.Text.TaylorSecond.NLI6.C8519146937.Shard00
import Kepler.Text.TaylorSecond.NLI6.C8519146937.Shard01
import Kepler.Text.TaylorSecond.NLI6.C8519146937.Shard02
import Kepler.Text.TaylorSecond.NLI6.C8519146937.Shard03
import Kepler.Text.TaylorSecond.NLI6.C8519146937.Shard04
import Kepler.Text.TaylorSecond.NLI6.C8519146937.Shard05
import Kepler.Text.TaylorSecond.NLI6.C8519146937.Shard06
import Kepler.Text.TaylorSecond.NLI6.C8519146937.Shard07

namespace Kepler.Text.TaylorSecond.NLI6.C8519146937

open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6 (Box6 PosTree6)

set_option autoImplicit false

/-- The exact certificate root box (QR literals from the stage0 search). -/
def rootBox : Box6 where
  lo := ![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]
  hi := ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]

def topTree : PosTree6 (fun x => wingDom x → 0 < targetFun x) :=
  PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 0 ⟨(6469 : Int), 1249⟩
    (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 1 ⟨(6469 : Int), 1249⟩
    (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 2 ⟨(6469 : Int), 1249⟩
    (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 3 ⟨(6469 : Int), 1249⟩
    (PosTree6.leaf Shard00.shardBox Shard00.shard_pos)
    (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 0 ⟨(11469 : Int), 2499⟩
    (PosTree6.leaf Shard01.shardBox Shard01.shard_pos)
    (PosTree6.leaf Shard02.shardBox Shard02.shard_pos)))
    (PosTree6.leaf Shard03.shardBox Shard03.shard_pos))
    (PosTree6.leaf Shard04.shardBox Shard04.shard_pos))
    (PosTree6.node (⟨![⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 1 ⟨(6469 : Int), 1249⟩
    (PosTree6.node (⟨![⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 2 ⟨(6469 : Int), 1249⟩
    (PosTree6.leaf Shard05.shardBox Shard05.shard_pos)
    (PosTree6.leaf Shard06.shardBox Shard06.shard_pos))
    (PosTree6.leaf Shard07.shardBox Shard07.shard_pos))

theorem topTree_covers : topTree.coversB = true := by rfl

theorem hleaf_wing (x : Fin 6 → ℝ) (hx : rootBox.mem x) (hd : wingDom x) :
    0 < targetFun x :=
  PosTree6.covers_point topTree topTree_covers hx hd

#print axioms hleaf_wing

end Kepler.Text.TaylorSecond.NLI6.C8519146937