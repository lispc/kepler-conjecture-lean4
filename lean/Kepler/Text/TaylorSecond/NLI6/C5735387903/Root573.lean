/-
Kepler.Text.TaylorSecond.NLI6.C5735387903.Root573 — lane `lp-5735-packed-close-w1` (2026-12-08).

End-to-end assembly for LP #90 / Kc 5735387903 (`dihY > 0.852` on `[2.0, 2.52]^6`):
combines all 12 packed K2T shards (534 certified leaves + 82 V4-pruned leaves)
via the top PosTree6 and `StmtBridge573.bank_bridge_090` into `lp573_proved`.

Generated whole-file by `emit_5735.py`. Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.C5735387903.StmtBridge573
import Kepler.Text.TaylorSecond.NLI6.C5735387903.Shard00
import Kepler.Text.TaylorSecond.NLI6.C5735387903.Shard01
import Kepler.Text.TaylorSecond.NLI6.C5735387903.Shard02
import Kepler.Text.TaylorSecond.NLI6.C5735387903.Shard03
import Kepler.Text.TaylorSecond.NLI6.C5735387903.Shard04
import Kepler.Text.TaylorSecond.NLI6.C5735387903.Shard05
import Kepler.Text.TaylorSecond.NLI6.C5735387903.Shard06
import Kepler.Text.TaylorSecond.NLI6.C5735387903.Shard07
import Kepler.Text.TaylorSecond.NLI6.C5735387903.Shard08
import Kepler.Text.TaylorSecond.NLI6.C5735387903.Shard09
import Kepler.Text.TaylorSecond.NLI6.C5735387903.Shard10
import Kepler.Text.TaylorSecond.NLI6.C5735387903.Shard11

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C5735387903

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6 (Box6 PosTree6)

set_option autoImplicit false

def topTree : PosTree6 (fun x => v4Dom x → 0 < targetFun573 x) :=
  PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩]⟩ : Box6) 0 ⟨(6469 : Int), 1249⟩
  (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩]⟩ : Box6) 1 ⟨(6469 : Int), 1249⟩
    (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩]⟩ : Box6) 2 ⟨(6469 : Int), 1249⟩
      (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩]⟩ : Box6) 4 ⟨(6469 : Int), 1249⟩
        (PosTree6.leaf Shard00.shardBox Shard00.shard_pos)
        (PosTree6.leaf Shard01.shardBox Shard01.shard_pos))
      (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩]⟩ : Box6) 4 ⟨(6469 : Int), 1249⟩
        (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩]⟩ : Box6) 5 ⟨(6469 : Int), 1249⟩
          (PosTree6.leaf Shard02.shardBox Shard02.shard_pos)
          (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩], ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩]⟩ : Box6) 0 ⟨(11469 : Int), 2499⟩
            (PosTree6.leaf Shard03.shardBox Shard03.shard_pos)
            (PosTree6.leaf Shard04.shardBox Shard04.shard_pos)))
        (PosTree6.leaf Shard05.shardBox Shard05.shard_pos)))
    (PosTree6.node (⟨![⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩]⟩ : Box6) 2 ⟨(6469 : Int), 1249⟩
      (PosTree6.leaf Shard06.shardBox Shard06.shard_pos)
      (PosTree6.leaf Shard07.shardBox Shard07.shard_pos)))
  (PosTree6.node (⟨![⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩]⟩ : Box6) 1 ⟨(6469 : Int), 1249⟩
    (PosTree6.node (⟨![⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩]⟩ : Box6) 2 ⟨(6469 : Int), 1249⟩
      (PosTree6.leaf Shard08.shardBox Shard08.shard_pos)
      (PosTree6.node (⟨![⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩], ![⟨(3969 : Int), 624⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩]⟩ : Box6) 4 ⟨(6469 : Int), 1249⟩
        (PosTree6.leaf Shard09.shardBox Shard09.shard_pos)
        (PosTree6.leaf Shard10.shardBox Shard10.shard_pos)))
    (PosTree6.leaf Shard11.shardBox Shard11.shard_pos))

theorem topTree_covers : topTree.coversB = true := by rfl

theorem hleaf573_v4 (x : Fin 6 → ℝ) (hx : rootBox573.mem x) (hd : v4Dom x) :
    0 < targetFun573 x :=
  PosTree6.covers_point topTree topTree_covers hx hd

/-- Full `[2.0, 2.52]^6` discharge of `lpIneqStatement_090` (`5735387903`). -/
theorem lp573_proved :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      ((2.0 : ℝ) ≤ y1 ∧ y1 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y2 ∧ y2 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y3 ∧ y3 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y4 ∧ y4 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y5 ∧ y5 ≤ (2.52 : ℝ)) →
      ((2.0 : ℝ) ≤ y6 ∧ y6 ≤ (2.52 : ℝ)) →
      ((dihY y1 y2 y3 y4 y5 y6) > (0.852 : ℝ)) :=
  bank_bridge_090 hleaf573_v4

#print axioms topTree_covers
#print axioms hleaf573_v4
#print axioms lp573_proved

end C5735387903
end NLI6
end Kepler.Text.TaylorSecond