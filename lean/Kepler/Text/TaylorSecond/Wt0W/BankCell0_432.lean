/-
Bank wiring for `QZECFIC wt0` (Assembly debt `nliCell3QZECFICwt0`), lane
`wt0-cell-80-w1`, compiled on Lean 4.32 (flat module names `Kepler.NliBanks18`,
`Kepler.Text.PackingAuto21`; every namespace used here is the same in the
current repo, so landing changes only the `import` paths).

The cell0 Taylor tree is proved above (`Cell0Glue`): **80** unconditional pass
leaves + 79 glue ⇒ `cell0_root`/`cell0_hcell0`.  Pass 79 (id 158, path
`RRRR`) is closed by the three-branch `dMatan`/`dMatanOK` of lane
`wt0-matan-neg-w1` (DEF-FIX charter `matan-neg-branch`), so it is no longer a
hypothesis.

This file reduces `Kepler.Text.bank_QZECFICwt0` to two explicit items:

* `hbridge`  — the cell0 formula bridge, stated in y-space:
               `pc3 y4 y5 y6 = f263 ![y4^2, y5^2, y6^2]` on the cell0 box (R1);
* `hrest`    — kernel positivity on the bank box outside cell0, i.e. the seven
               sibling HOL cells 13068..13074 (R2).

No `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.Banks.Cell3.NliBanks18
import Kepler.Text.PackingAuto21
import Kepler.Text.TaylorSecond.Wt0W.Cell0Glue

namespace Kepler.Text.TaylorSecond
namespace Wt0Cell80

open Kepler.Text
open Kepler.NliBanks18
open Wt0GI

/-- The cell0 root box in x-coordinates (`x4, x5, x6`), verbatim from
`cell0_tree80.json` (the same literals as `Cell0Glue.G0Box`). -/
def cell0x (x : Fin 3 → ℝ) : Prop :=
  x 0 ∈ Set.Icc ((40401 : ℝ) / 10000) ((485510066029 : ℝ) / 80000000000) ∧
  x 1 ∈ Set.Icc ((402755033013 : ℝ) / 80000000000) ((485510066029 : ℝ) / 80000000000) ∧
  x 2 ∈ Set.Icc ((402755033013 : ℝ) / 80000000000) ((485510066029 : ℝ) / 80000000000)

/-- The cell0 box read in y-coordinates (`x_i = y_i ^ 2`). -/
def inCell0 (y4 y5 y6 : ℝ) : Prop :=
  cell0x ![y4 * y4, y5 * y5, y6 * y6]

/-- **cell0 kernel positivity** in `pc3` form: from the cell0 tree
(`hcell0`, unconditional) plus the y-space formula bridge. -/
theorem cell0_pc3
    (hbridge : ∀ y4 y5 y6 : ℝ, inCell0 y4 y5 y6 →
      pc3 y4 y5 y6 = f263 ![y4 * y4, y5 * y5, y6 * y6]) :
    ∀ y4 y5 y6 : ℝ, inCell0 y4 y5 y6 → 0 < pc3 y4 y5 y6 := by
  intro y4 y5 y6 hy
  rw [hbridge y4 y5 y6 hy]
  exact cell0_hcell0 _ hy

/-- **The wt0 bank, cell0 wired**: `bank_QZECFICwt0` from the cell0 tree
(unconditional), the cell0 formula bridge and the seven sibling cells. -/
theorem nliCell3QZECFICwt0_of_cell0
    (hbridge : ∀ y4 y5 y6 : ℝ, inCell0 y4 y5 y6 →
      pc3 y4 y5 y6 = f263 ![y4 * y4, y5 * y5, y6 * y6])
    (hrest : ∀ y4 y5 y6 : ℝ, (2.01 : ℝ) ≤ y4 → y4 ≤ 2 * hminus →
      2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      ¬ inCell0 y4 y5 y6 → 0 < pc3 y4 y5 y6) :
    bank_QZECFICwt0 := by
  intro y1 y2 y3 y4 y5 y6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  obtain rfl : y1 = 1 := le_antisymm h1' h1
  obtain rfl : y2 = 1 := le_antisymm h2' h2
  obtain rfl : y3 = 1 := le_antisymm h3' h3
  rw [nb18_indep]
  by_cases hc : inCell0 y4 y5 y6
  · exact cell0_pc3 hbridge y4 y5 y6 hc
  · exact hrest y4 y5 y6 h4 h4' h5 h5' h6 h6' hc

#print axioms cell0_pc3
#print axioms nliCell3QZECFICwt0_of_cell0

end Wt0Cell80
end Kepler.Text.TaylorSecond
