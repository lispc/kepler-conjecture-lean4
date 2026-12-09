/-
Kepler.Text.TaylorSecond.NLI6.LP542Res.Root — lane `lp-v10-residual-w1` (wave 6, 542 C1-reduction).

End-to-end assembly: 1259 certified leaves + 98 wing-pruned
across 34 shards via the top PosTree6, exported as `hleaf_wing` on the
exact QR root box (wing fundamental domain).
-/
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Common
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard00
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard01
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard02
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard03
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard04
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard05
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard06
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard07
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard08
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard09
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard10
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard11
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard12
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard13
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard14
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard15
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard16
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard17
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard18
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard19
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard20
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard21
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard22
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard23
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard24
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard25
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard26
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard27
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard28
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard29
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard30
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard31
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard32
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Shard33

namespace Kepler.Text.TaylorSecond.NLI6.LP542Res

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6 (Box6 PosTree6)

set_option autoImplicit false

def rootBox : Box6 where
  lo := ![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]
  hi := ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]

def topTree : PosTree6 (fun x => wingDom x → res542Pred x) :=
  PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 0 ⟨(6469 : Int), 1249⟩
    (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 1 ⟨(6469 : Int), 1249⟩
    (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 2 ⟨(6469 : Int), 1249⟩
    (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 3 ⟨(203497 : Int), 19999⟩
    (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(203497 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 0 ⟨(11469 : Int), 2499⟩
    (PosTree6.leaf Shard00.shardBox Shard00.shard_pos)
    (PosTree6.leaf Shard01.shardBox Shard01.shard_pos))
    (PosTree6.leaf Shard02.shardBox Shard02.shard_pos))
    (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 3 ⟨(203497 : Int), 19999⟩
    (PosTree6.leaf Shard03.shardBox Shard03.shard_pos)
    (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(203497 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 0 ⟨(11469 : Int), 2499⟩
    (PosTree6.leaf Shard04.shardBox Shard04.shard_pos)
    (PosTree6.leaf Shard05.shardBox Shard05.shard_pos))))
    (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 2 ⟨(6469 : Int), 1249⟩
    (PosTree6.leaf Shard06.shardBox Shard06.shard_pos)
    (PosTree6.leaf Shard07.shardBox Shard07.shard_pos)))
    (PosTree6.node (⟨![⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 1 ⟨(6469 : Int), 1249⟩
    (PosTree6.node (⟨![⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 2 ⟨(6469 : Int), 1249⟩
    (PosTree6.node (⟨![⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 3 ⟨(203497 : Int), 19999⟩
    (PosTree6.node (⟨![⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(203497 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 0 ⟨(14407 : Int), 2499⟩
    (PosTree6.node (⟨![⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(14407 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(203497 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 1 ⟨(11469 : Int), 2499⟩
    (PosTree6.leaf Shard08.shardBox Shard08.shard_pos)
    (PosTree6.leaf Shard09.shardBox Shard09.shard_pos))
    (PosTree6.node (⟨![⟨(14407 : Int), 2499⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(203497 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 1 ⟨(11469 : Int), 2499⟩
    (PosTree6.node (⟨![⟨(14407 : Int), 2499⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(11469 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(203497 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 2 ⟨(11469 : Int), 2499⟩
    (PosTree6.leaf Shard10.shardBox Shard10.shard_pos)
    (PosTree6.leaf Shard11.shardBox Shard11.shard_pos))
    (PosTree6.node (⟨![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(203497 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 2 ⟨(11469 : Int), 2499⟩
    (PosTree6.leaf Shard12.shardBox Shard12.shard_pos)
    (PosTree6.leaf Shard13.shardBox Shard13.shard_pos))))
    (PosTree6.leaf Shard14.shardBox Shard14.shard_pos))
    (PosTree6.node (⟨![⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 3 ⟨(203497 : Int), 19999⟩
    (PosTree6.node (⟨![⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(203497 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 0 ⟨(14407 : Int), 2499⟩
    (PosTree6.leaf Shard15.shardBox Shard15.shard_pos)
    (PosTree6.node (⟨![⟨(14407 : Int), 2499⟩, ⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(203497 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 1 ⟨(11469 : Int), 2499⟩
    (PosTree6.node (⟨![⟨(14407 : Int), 2499⟩, ⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(11469 : Int), 2499⟩, ⟨(3969 : Int), 624⟩, ⟨(203497 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 2 ⟨(14407 : Int), 2499⟩
    (PosTree6.leaf Shard16.shardBox Shard16.shard_pos)
    (PosTree6.leaf Shard17.shardBox Shard17.shard_pos))
    (PosTree6.leaf Shard18.shardBox Shard18.shard_pos)))
    (PosTree6.node (⟨![⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(203497 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 0 ⟨(14407 : Int), 2499⟩
    (PosTree6.node (⟨![⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(203497 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(14407 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 1 ⟨(11469 : Int), 2499⟩
    (PosTree6.leaf Shard19.shardBox Shard19.shard_pos)
    (PosTree6.leaf Shard20.shardBox Shard20.shard_pos))
    (PosTree6.node (⟨![⟨(14407 : Int), 2499⟩, ⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(203497 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 1 ⟨(11469 : Int), 2499⟩
    (PosTree6.node (⟨![⟨(14407 : Int), 2499⟩, ⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(203497 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(11469 : Int), 2499⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 2 ⟨(14407 : Int), 2499⟩
    (PosTree6.leaf Shard21.shardBox Shard21.shard_pos)
    (PosTree6.node (⟨![⟨(14407 : Int), 2499⟩, ⟨(4 : Int), 0⟩, ⟨(14407 : Int), 2499⟩, ⟨(203497 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(11469 : Int), 2499⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 3 ⟨(429289 : Int), 39999⟩
    (PosTree6.leaf Shard22.shardBox Shard22.shard_pos)
    (PosTree6.leaf Shard23.shardBox Shard23.shard_pos)))
    (PosTree6.node (⟨![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(203497 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 2 ⟨(14407 : Int), 2499⟩
    (PosTree6.leaf Shard24.shardBox Shard24.shard_pos)
    (PosTree6.node (⟨![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(203497 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 3 ⟨(429289 : Int), 39999⟩
    (PosTree6.leaf Shard25.shardBox Shard25.shard_pos)
    (PosTree6.leaf Shard26.shardBox Shard26.shard_pos)))))))
    (PosTree6.node (⟨![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 2 ⟨(6469 : Int), 1249⟩
    (PosTree6.leaf Shard27.shardBox Shard27.shard_pos)
    (PosTree6.node (⟨![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 3 ⟨(203497 : Int), 19999⟩
    (PosTree6.leaf Shard28.shardBox Shard28.shard_pos)
    (PosTree6.node (⟨![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(203497 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 0 ⟨(14407 : Int), 2499⟩
    (PosTree6.leaf Shard29.shardBox Shard29.shard_pos)
    (PosTree6.node (⟨![⟨(14407 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(203497 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 1 ⟨(14407 : Int), 2499⟩
    (PosTree6.node (⟨![⟨(14407 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(203497 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(14407 : Int), 2499⟩, ⟨(3969 : Int), 624⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 2 ⟨(14407 : Int), 2499⟩
    (PosTree6.node (⟨![⟨(14407 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(203497 : Int), 19999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7056 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]⟩ : Box6) 3 ⟨(429289 : Int), 39999⟩
    (PosTree6.leaf Shard30.shardBox Shard30.shard_pos)
    (PosTree6.leaf Shard31.shardBox Shard31.shard_pos))
    (PosTree6.leaf Shard32.shardBox Shard32.shard_pos))
    (PosTree6.leaf Shard33.shardBox Shard33.shard_pos))))))

theorem topTree_covers : topTree.coversB = true := by rfl

theorem hleaf_wing (x : Fin 6 → ℝ) (hx : rootBox.mem x) (hd : wingDom x) :
    res542Pred x :=
  PosTree6.covers_point topTree topTree_covers hx hd

#print axioms hleaf_wing

end Kepler.Text.TaylorSecond.NLI6.LP542Res
