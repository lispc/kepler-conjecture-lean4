/-
Kepler.Text.TaylorSecond.NLI6.C4652969746.C1.Root — lane `lp-batchA-close-w2` (2026-12-09).

End-to-end assembly for c50_1 / LP #125 (4652969746 1): all 48 certified leaves
(+ 3 wing-pruned leaves) across 1 shards via the top
PosTree6, exported as `hleaf_wing` on the exact QR rootBox (wing fundamental
domain). The y-space monotone chains live in the family StmtBridge.

Generated whole-file by `emit_shards.py`. Trust: standard three only; zero new axioms.
-/
import Kepler.Text.TaylorSecond.NLI6.C4652969746.C1.Common
import Kepler.Text.TaylorSecond.NLI6.C4652969746.C1.Shard00

namespace Kepler.Text.TaylorSecond.NLI6.C4652969746.C1

open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6 (Box6 PosTree6)

set_option autoImplicit false

/-- The exact certificate root box (QR literals from the stage0 search). -/
def rootBox : Box6 where
  lo := ![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(473976441 : Int), 99999999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]
  hi := ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(473976441 : Int), 99999999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]

def topTree : PosTree6 (fun x => wingDom x → 0 < targetFun x) :=
  PosTree6.leaf Shard00.shardBox Shard00.shard_pos

theorem topTree_covers : topTree.coversB = true := by rfl

theorem hleaf_wing (x : Fin 6 → ℝ) (hx : rootBox.mem x) (hd : wingDom x) :
    0 < targetFun x :=
  PosTree6.covers_point topTree topTree_covers hx hd

#print axioms hleaf_wing

end Kepler.Text.TaylorSecond.NLI6.C4652969746.C1