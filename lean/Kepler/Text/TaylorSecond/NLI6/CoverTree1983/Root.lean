/-
Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Root — lane `c549-cover-tree-1983-w1`
(C549 G5 pre-work, 2026-11-30).  Generated whole-file by `gen_cover_tree.py`.
Top level of the 1,983-leaf cover: the 16 depth-4 shard boxes as a 16-leaf
`PosTree6` over the x-space root box `[4, 3969/625]^6` (square image of the
G3 pilot y-box `[2, 63/25]^6`).

The 16 leaf theorems are the shard coverage facts (`Shard*.shard_covers` from
the sibling modules, still over abstract leaf hypotheses — no G4 leaf module,
no `sRoot`).  `root_covers_full` composes all the way down to the 1,983
per-leaf hypotheses.  Trust: no `axiom` / `sorry` / `admit` / `native_decide` /
`set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Base
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard0000
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard0001
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard0010
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard0011
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard0100
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard0101
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard0110
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard0111
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard1000
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard1001
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard1010
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard1011
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard1100
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard1101
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard1110
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Shard1111

namespace Kepler.Text.TaylorSecond.NLI6
namespace CoverTree1983
namespace Root

/-! ### The 15 internal boxes of the depth-4 skeleton (dims 0..3, cut `6469/1250`) -/

/-- Root box `[4, 3969/625]^6`. -/
def boxR : Box6 := mkBox q4 q4 q4 q4 q4 q4 qH qH qH qH qH qH
def box0 : Box6 := mkBox q4 q4 q4 q4 q4 q4 qc qH qH qH qH qH
def box1 : Box6 := mkBox qc q4 q4 q4 q4 q4 qH qH qH qH qH qH
def box00 : Box6 := mkBox q4 q4 q4 q4 q4 q4 qc qc qH qH qH qH
def box01 : Box6 := mkBox q4 qc q4 q4 q4 q4 qc qH qH qH qH qH
def box10 : Box6 := mkBox qc q4 q4 q4 q4 q4 qH qc qH qH qH qH
def box11 : Box6 := mkBox qc qc q4 q4 q4 q4 qH qH qH qH qH qH
def box000 : Box6 := mkBox q4 q4 q4 q4 q4 q4 qc qc qc qH qH qH
def box001 : Box6 := mkBox q4 q4 qc q4 q4 q4 qc qc qH qH qH qH
def box010 : Box6 := mkBox q4 qc q4 q4 q4 q4 qc qH qc qH qH qH
def box011 : Box6 := mkBox q4 qc qc q4 q4 q4 qc qH qH qH qH qH
def box100 : Box6 := mkBox qc q4 q4 q4 q4 q4 qH qc qc qH qH qH
def box101 : Box6 := mkBox qc q4 qc q4 q4 q4 qH qc qH qH qH qH
def box110 : Box6 := mkBox qc qc q4 q4 q4 q4 qH qH qc qH qH qH
def box111 : Box6 := mkBox qc qc qc q4 q4 q4 qH qH qH qH qH qH

/-! ### The 16-leaf root tree -/

/-- The 16-leaf root tree: dimension `k` is split at depth `k` (0..3), cut
`6469/1250` everywhere, dims 4,5 whole; leaves carry the 16 shard coverage
facts. -/
def rootTree {P : (Fin 6 → ℝ) → Prop}
    (e0 : ∀ x, Shard0000.shardBox.mem x → P x)
    (e1 : ∀ x, Shard0001.shardBox.mem x → P x)
    (e2 : ∀ x, Shard0010.shardBox.mem x → P x)
    (e3 : ∀ x, Shard0011.shardBox.mem x → P x)
    (e4 : ∀ x, Shard0100.shardBox.mem x → P x)
    (e5 : ∀ x, Shard0101.shardBox.mem x → P x)
    (e6 : ∀ x, Shard0110.shardBox.mem x → P x)
    (e7 : ∀ x, Shard0111.shardBox.mem x → P x)
    (e8 : ∀ x, Shard1000.shardBox.mem x → P x)
    (e9 : ∀ x, Shard1001.shardBox.mem x → P x)
    (e10 : ∀ x, Shard1010.shardBox.mem x → P x)
    (e11 : ∀ x, Shard1011.shardBox.mem x → P x)
    (e12 : ∀ x, Shard1100.shardBox.mem x → P x)
    (e13 : ∀ x, Shard1101.shardBox.mem x → P x)
    (e14 : ∀ x, Shard1110.shardBox.mem x → P x)
    (e15 : ∀ x, Shard1111.shardBox.mem x → P x)
    : PosTree6 P :=
  (.node boxR 0 qc
    (.node box0 1 qc
      (.node box00 2 qc
        (.node box000 3 qc
          (.leaf Shard0000.shardBox e0)
          (.leaf Shard0001.shardBox e1))
        (.node box001 3 qc
          (.leaf Shard0010.shardBox e2)
          (.leaf Shard0011.shardBox e3)))
      (.node box01 2 qc
        (.node box010 3 qc
          (.leaf Shard0100.shardBox e4)
          (.leaf Shard0101.shardBox e5))
        (.node box011 3 qc
          (.leaf Shard0110.shardBox e6)
          (.leaf Shard0111.shardBox e7))))
    (.node box1 1 qc
      (.node box10 2 qc
        (.node box100 3 qc
          (.leaf Shard1000.shardBox e8)
          (.leaf Shard1001.shardBox e9))
        (.node box101 3 qc
          (.leaf Shard1010.shardBox e10)
          (.leaf Shard1011.shardBox e11)))
      (.node box11 2 qc
        (.node box110 3 qc
          (.leaf Shard1100.shardBox e12)
          (.leaf Shard1101.shardBox e13))
        (.node box111 3 qc
          (.leaf Shard1110.shardBox e14)
          (.leaf Shard1111.shardBox e15)))))

/-- One kernel reduction checks the 16-leaf root tree (`rfl`). -/
theorem root_coversB {P : (Fin 6 → ℝ) → Prop}
    (e0 : ∀ x, Shard0000.shardBox.mem x → P x)
    (e1 : ∀ x, Shard0001.shardBox.mem x → P x)
    (e2 : ∀ x, Shard0010.shardBox.mem x → P x)
    (e3 : ∀ x, Shard0011.shardBox.mem x → P x)
    (e4 : ∀ x, Shard0100.shardBox.mem x → P x)
    (e5 : ∀ x, Shard0101.shardBox.mem x → P x)
    (e6 : ∀ x, Shard0110.shardBox.mem x → P x)
    (e7 : ∀ x, Shard0111.shardBox.mem x → P x)
    (e8 : ∀ x, Shard1000.shardBox.mem x → P x)
    (e9 : ∀ x, Shard1001.shardBox.mem x → P x)
    (e10 : ∀ x, Shard1010.shardBox.mem x → P x)
    (e11 : ∀ x, Shard1011.shardBox.mem x → P x)
    (e12 : ∀ x, Shard1100.shardBox.mem x → P x)
    (e13 : ∀ x, Shard1101.shardBox.mem x → P x)
    (e14 : ∀ x, Shard1110.shardBox.mem x → P x)
    (e15 : ∀ x, Shard1111.shardBox.mem x → P x) :
    (rootTree e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15).coversB = true := by
  rfl

/-- Root coverage: every point of `[4, 3969/625]^6` lies in some shard, so the
shard coverage fact gives `P` there (`PosTree6.covers_point`, 16-leaf
combination). -/
theorem root_covers {P : (Fin 6 → ℝ) → Prop}
    (e0 : ∀ x, Shard0000.shardBox.mem x → P x)
    (e1 : ∀ x, Shard0001.shardBox.mem x → P x)
    (e2 : ∀ x, Shard0010.shardBox.mem x → P x)
    (e3 : ∀ x, Shard0011.shardBox.mem x → P x)
    (e4 : ∀ x, Shard0100.shardBox.mem x → P x)
    (e5 : ∀ x, Shard0101.shardBox.mem x → P x)
    (e6 : ∀ x, Shard0110.shardBox.mem x → P x)
    (e7 : ∀ x, Shard0111.shardBox.mem x → P x)
    (e8 : ∀ x, Shard1000.shardBox.mem x → P x)
    (e9 : ∀ x, Shard1001.shardBox.mem x → P x)
    (e10 : ∀ x, Shard1010.shardBox.mem x → P x)
    (e11 : ∀ x, Shard1011.shardBox.mem x → P x)
    (e12 : ∀ x, Shard1100.shardBox.mem x → P x)
    (e13 : ∀ x, Shard1101.shardBox.mem x → P x)
    (e14 : ∀ x, Shard1110.shardBox.mem x → P x)
    (e15 : ∀ x, Shard1111.shardBox.mem x → P x)
    (x : Fin 6 → ℝ) (hx : boxR.mem x) : P x :=
  PosTree6.covers_point (rootTree e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15) (root_coversB e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15) (x := x) hx

/-- Full-height composition: from the 1,983 per-leaf hypotheses through the 16
shard coverage facts to the root box. -/
theorem root_covers_full {P : (Fin 6 → ℝ) → Prop}
    (h0 : ∀ j : Fin 147, ∀ x, (Shard0000.leafB j).mem x → P x)
    (h1 : ∀ j : Fin 138, ∀ x, (Shard0001.leafB j).mem x → P x)
    (h2 : ∀ j : Fin 171, ∀ x, (Shard0010.leafB j).mem x → P x)
    (h3 : ∀ j : Fin 116, ∀ x, (Shard0011.leafB j).mem x → P x)
    (h4 : ∀ j : Fin 168, ∀ x, (Shard0100.leafB j).mem x → P x)
    (h5 : ∀ j : Fin 113, ∀ x, (Shard0101.leafB j).mem x → P x)
    (h6 : ∀ j : Fin 150, ∀ x, (Shard0110.leafB j).mem x → P x)
    (h7 : ∀ j : Fin 96, ∀ x, (Shard0111.leafB j).mem x → P x)
    (h8 : ∀ j : Fin 119, ∀ x, (Shard1000.leafB j).mem x → P x)
    (h9 : ∀ j : Fin 186, ∀ x, (Shard1001.leafB j).mem x → P x)
    (h10 : ∀ j : Fin 106, ∀ x, (Shard1010.leafB j).mem x → P x)
    (h11 : ∀ j : Fin 101, ∀ x, (Shard1011.leafB j).mem x → P x)
    (h12 : ∀ j : Fin 106, ∀ x, (Shard1100.leafB j).mem x → P x)
    (h13 : ∀ j : Fin 99, ∀ x, (Shard1101.leafB j).mem x → P x)
    (h14 : ∀ j : Fin 92, ∀ x, (Shard1110.leafB j).mem x → P x)
    (h15 : ∀ j : Fin 75, ∀ x, (Shard1111.leafB j).mem x → P x)
    (x : Fin 6 → ℝ) (hx : boxR.mem x) : P x :=
  root_covers (Shard0000.shard_covers h0) (Shard0001.shard_covers h1) (Shard0010.shard_covers h2) (Shard0011.shard_covers h3) (Shard0100.shard_covers h4) (Shard0101.shard_covers h5) (Shard0110.shard_covers h6) (Shard0111.shard_covers h7) (Shard1000.shard_covers h8) (Shard1001.shard_covers h9) (Shard1010.shard_covers h10) (Shard1011.shard_covers h11) (Shard1100.shard_covers h12) (Shard1101.shard_covers h13) (Shard1110.shard_covers h14) (Shard1111.shard_covers h15) x hx

/-! ## Axiom audit -/

#print axioms root_coversB
#print axioms root_covers
#print axioms root_covers_full

end Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Root
