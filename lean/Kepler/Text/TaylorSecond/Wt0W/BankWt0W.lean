/-
The wt0 bank, **unconditional**: `bank_QZECFICwt0` from the eight cell trees
(cell0 in `Wt0Cell80`, cell1/cell3 in `Wt0Sib.C1`/`Wt0Sib.C3`, cell2/4/5/6/7 in
`Wt0Sib.C2`/`C4`/`C5`/`C6`/`C7` after the `t > 1` w-form DEF-FIX), plus the R1
formula bridge (`Wt0Cell7.wt0_pc3_eq_f263`) and the eight-box cover
(`Wt0Sib7.cover8`).

The five `nliCell3QZECFICwt0_cells7` hypotheses are discharged here; the cover
proof itself is re-used verbatim.
-/
import Kepler.Text.TaylorSecond.Wt0W.Wt0SibCover
import Kepler.Text.TaylorSecond.Wt0W.Cell2Glue
import Kepler.Text.TaylorSecond.Wt0W.Cell4Glue
import Kepler.Text.TaylorSecond.Wt0W.Cell5Glue
import Kepler.Text.TaylorSecond.Wt0W.Cell6Glue
import Kepler.Text.TaylorSecond.Wt0W.Cell7Glue

namespace Kepler.Text.TaylorSecond
namespace Wt0Sib7

open Kepler.Text
open Kepler.NliBanks18
open Kepler.Text.TaylorSecond.Wt0Cell80
open Kepler.Text.TaylorSecond.Wt0GI

set_option autoImplicit false

/-- cell2 positivity in `f263` form, from the emitted tree root (60 pass leaves). -/
theorem cell2_hcell_f263 : ∀ x : Fin 3 → ℝ, cell2x x → 0 < f263 x :=
  fun x hx => Kepler.Text.TaylorSecond.Wt0Sib.C2.cell2_hcell x (by simpa only [cell2x] using hx)

/-- cell4 positivity in `f263` form, from the emitted tree root (64 pass leaves). -/
theorem cell4_hcell_f263 : ∀ x : Fin 3 → ℝ, cell4x x → 0 < f263 x :=
  fun x hx => Kepler.Text.TaylorSecond.Wt0Sib.C4.cell4_hcell x (by simpa only [cell4x] using hx)

/-- cell5 positivity in `f263` form, from the emitted tree root (84 pass leaves). -/
theorem cell5_hcell_f263 : ∀ x : Fin 3 → ℝ, cell5x x → 0 < f263 x :=
  fun x hx => Kepler.Text.TaylorSecond.Wt0Sib.C5.cell5_hcell x (by simpa only [cell5x] using hx)

/-- cell6 positivity in `f263` form, from the emitted tree root (40 pass leaves). -/
theorem cell6_hcell_f263 : ∀ x : Fin 3 → ℝ, cell6x x → 0 < f263 x :=
  fun x hx => Kepler.Text.TaylorSecond.Wt0Sib.C6.cell6_hcell x (by simpa only [cell6x] using hx)

/-- cell7 positivity in `f263` form, from the emitted tree root (160 pass leaves). -/
theorem cell7_hcell_f263 : ∀ x : Fin 3 → ℝ, cell7x x → 0 < f263 x :=
  fun x hx => Kepler.Text.TaylorSecond.Wt0Sib.C7.cell7_hcell x (by simpa only [cell7x] using hx)

/-- **The wt0 bank, unconditional** (previously `nliCell3QZECFICwt0` with the
five blocked cell roots as hypotheses). -/
theorem nliCell3QZECFICwt0_uncond : bank_QZECFICwt0 :=
  nliCell3QZECFICwt0_cells7 cell2_hcell_f263 cell4_hcell_f263 cell5_hcell_f263
    cell6_hcell_f263 cell7_hcell_f263

#check @nliCell3QZECFICwt0_uncond

#print axioms cell2_hcell_f263
#print axioms cell4_hcell_f263
#print axioms cell5_hcell_f263
#print axioms cell6_hcell_f263
#print axioms cell7_hcell_f263
#print axioms nliCell3QZECFICwt0_uncond

end Wt0Sib7
end Kepler.Text.TaylorSecond
