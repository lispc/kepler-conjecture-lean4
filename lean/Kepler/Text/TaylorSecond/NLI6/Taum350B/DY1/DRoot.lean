/-
Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.DRoot — lane `lp350-routeB-w1` (2026-12-10).
Step 2 DY1 assembly: 621 D + 19 P + 46 pruned across 14 shards.
Trust: standard three only; zero new axioms.
-/
import Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.DCommon
import Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.Shard00
import Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.Shard01
import Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.Shard02
import Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.Shard03
import Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.Shard04
import Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.Shard05
import Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.Shard06
import Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.Shard07
import Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.Shard08
import Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.Shard09
import Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.Shard10
import Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.Shard11
import Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.Shard12
import Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.Shard13

namespace Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6 (Box6 PosTree6)
open Kepler.Text.TaylorSecond.NLI6.Taum350B (dy1Target deltaPinY wingDom)
set_option autoImplicit false

def rootBox : Box6 where
  lo := ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
  hi := ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩]

def topTree : PosTree6 (fun y => wingDom y → dy1Pred y) :=
  PosTree6.node (⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩]⟩ : Box6) 0 ⟨(113 : Int), 49⟩
    (PosTree6.node (⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩]⟩ : Box6) 1 ⟨(113 : Int), 49⟩
    (PosTree6.node (⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩]⟩ : Box6) 2 ⟨(113 : Int), 49⟩
    (PosTree6.node (⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩]⟩ : Box6) 4 ⟨(113 : Int), 49⟩
    (PosTree6.leaf Shard00.shardBox Shard00.shard_pos)
    (PosTree6.leaf Shard01.shardBox Shard01.shard_pos))
    (PosTree6.node (⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩]⟩ : Box6) 4 ⟨(113 : Int), 49⟩
    (PosTree6.leaf Shard02.shardBox Shard02.shard_pos)
    (PosTree6.leaf Shard03.shardBox Shard03.shard_pos)))
    (PosTree6.node (⟨![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩]⟩ : Box6) 2 ⟨(113 : Int), 49⟩
    (PosTree6.leaf Shard04.shardBox Shard04.shard_pos)
    (PosTree6.node (⟨![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩]⟩ : Box6) 4 ⟨(113 : Int), 49⟩
    (PosTree6.leaf Shard05.shardBox Shard05.shard_pos)
    (PosTree6.leaf Shard06.shardBox Shard06.shard_pos))))
    (PosTree6.node (⟨![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩]⟩ : Box6) 1 ⟨(113 : Int), 49⟩
    (PosTree6.node (⟨![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩]⟩ : Box6) 2 ⟨(113 : Int), 49⟩
    (PosTree6.node (⟨![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩]⟩ : Box6) 4 ⟨(113 : Int), 49⟩
    (PosTree6.node (⟨![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩]⟩ : Box6) 5 ⟨(113 : Int), 49⟩
    (PosTree6.leaf Shard07.shardBox Shard07.shard_pos)
    (PosTree6.leaf Shard08.shardBox Shard08.shard_pos))
    (PosTree6.leaf Shard09.shardBox Shard09.shard_pos))
    (PosTree6.node (⟨![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩]⟩ : Box6) 4 ⟨(113 : Int), 49⟩
    (PosTree6.leaf Shard10.shardBox Shard10.shard_pos)
    (PosTree6.leaf Shard11.shardBox Shard11.shard_pos)))
    (PosTree6.node (⟨![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩]⟩ : Box6) 2 ⟨(113 : Int), 49⟩
    (PosTree6.leaf Shard12.shardBox Shard12.shard_pos)
    (PosTree6.leaf Shard13.shardBox Shard13.shard_pos)))

theorem topTree_covers : topTree.coversB = true := by decide +kernel

theorem hleaf_wing (y : Fin 6 → ℝ) (hy : rootBox.mem y) (hd : wingDom y) : dy1Pred y :=
  PosTree6.covers_point topTree topTree_covers hy hd

/-- Exit theorem for Step 2: on `{y4 = 301/100}` with `y2 ≤ y3` and `98 ≤ deltaPinY`, `0 < dy1Target`. -/
theorem dy1Target_pos {y1 y2 y3 y5 y6 : ℝ}
    (h1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ 63 / 25)
    (h2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ 63 / 25)
    (h6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 63 / 25)
    (h23 : y2 ≤ y3)
    (hP : (98 : ℝ) ≤ deltaPinY ![y1, y2, y3, (301 : ℝ) / 100, y5, y6]) :
    0 < dy1Target ![y1, y2, y3, (301 : ℝ) / 100, y5, y6] := by
  have hymem : rootBox.mem ![y1, y2, y3, (301 : ℝ) / 100, y5, y6] := by
    intro i; fin_cases i
    · simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; norm_num [QR.toQ]; exact h1
    · simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; norm_num [QR.toQ]; exact h2
    · simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; norm_num [QR.toQ]; exact h3
    · simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; norm_num [QR.toQ]
    · simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; norm_num [QR.toQ]; exact h5
    · simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; norm_num [QR.toQ]; exact h6
  rcases hleaf_wing ![y1, y2, y3, (301 : ℝ) / 100, y5, y6] hymem h23 with hD | hPlt
  · exact hD
  · linarith

#print axioms dy1Target_pos
end Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1
