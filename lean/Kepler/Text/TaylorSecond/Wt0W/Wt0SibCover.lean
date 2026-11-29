/-
`hrest` (R2) from the cell cover + the R1 bridge — lane `wt0-cells7-r1-w1`.

Status of the eight wt0 prep cells under the **current** tag-8 `dMatan`:

* cell0 (13067): proved unconditionally (lane `wt0-matan-neg-w1`, `cell0_hcell0`);
* cell1 (13068): proved here (`Cell1Glue.cell1_hcell`, 66/65 after a 3-leaf
  refinement — see `CELLS7.md` §4);
* cell3 (13070): proved here (`Cell3Glue.cell3_hcell`, 59/58);
* cell2/4/5/6/7: **not certifiable** by the shipped P3 value bracket (the DP
  `matan` argument reaches 2.0–2.7 where `dP3`'s point error is 0.1–1.5):
  they enter as explicit hypotheses of the same `∀ x ∈ cellK, 0 < f263 x`
  shape.  This is a representation gap, not a false statement (see
  `CELLS7.md` §5 for the exact numbers and the proposed t>1 DEF-FIX).

What is proved unconditionally here:

* `cover8`: the eight x-boxes cover `[A,B] × [C,B] × [C,B]`;
* `hrest_cells7`: the bank box minus cell0, from the seven sibling roots;
* `nliCell3QZECFICwt0_cells7`: `bank_QZECFICwt0` from the five blocked cell
  roots (no `hrest`, no `hbridge` — the bridge is `NliWt0Bridge.wt0_pc3_eq_f263`).

No `axiom` / `sorry` / `admit` / `native_decide`; no statement change.
-/
import Kepler.Text.TaylorSecond.HminusTight18
import Kepler.Text.TaylorSecond.Wt0W.BankCell0_432
import Kepler.Text.TaylorSecond.Wt0W.NliWt0Bridge
import Kepler.Text.TaylorSecond.Wt0W.Cell1Glue
import Kepler.Text.TaylorSecond.Wt0W.Cell3Glue

namespace Kepler.Text.TaylorSecond
namespace Wt0Sib7

open Kepler.Text
open Kepler.NliBanks18
open Kepler.Text.TaylorSecond.Wt0Cell80
open Kepler.Text.TaylorSecond.Wt0Sib.C1
open Kepler.Text.TaylorSecond.Wt0Sib.C3
open Kepler.Text.TaylorSecond.Wt0Cell7
open Kepler.Text.TaylorSecond.Wt0GI

set_option autoImplicit false

/-! ## 1. The eight cell boxes (x-space, verbatim from `CELLS7.md` §1) -/

def cell1x (x : Fin 3 → ℝ) : Prop :=
  x 0 ∈ Set.Icc ((147824588023 : ℝ) / 32000000000) ((485510066029 : ℝ) / 80000000000) ∧
  x 1 ∈ Set.Icc ((402755033013 : ℝ) / 80000000000) ((485510066029 : ℝ) / 80000000000) ∧
  x 2 ∈ Set.Icc (4 : ℝ) ((1611020132059 : ℝ) / 320000000000)

def cell2x (x : Fin 3 → ℝ) : Prop :=
  x 0 ∈ Set.Icc ((40401 : ℝ) / 10000) ((184780735029 : ℝ) / 40000000000) ∧
  x 1 ∈ Set.Icc ((402755033013 : ℝ) / 80000000000) ((485510066029 : ℝ) / 80000000000) ∧
  x 2 ∈ Set.Icc (4 : ℝ) ((1611020132059 : ℝ) / 320000000000)

def cell3x (x : Fin 3 → ℝ) : Prop :=
  x 0 ∈ Set.Icc ((757106009031 : ℝ) / 160000000000) ((485510066029 : ℝ) / 80000000000) ∧
  x 1 ∈ Set.Icc (4 : ℝ) ((1611020132059 : ℝ) / 320000000000) ∧
  x 2 ∈ Set.Icc ((402755033013 : ℝ) / 80000000000) ((485510066029 : ℝ) / 80000000000)

def cell4x (x : Fin 3 → ℝ) : Prop :=
  x 0 ∈ Set.Icc ((40401 : ℝ) / 10000) ((94638251129 : ℝ) / 20000000000) ∧
  x 1 ∈ Set.Icc (4 : ℝ) ((1611020132059 : ℝ) / 320000000000) ∧
  x 2 ∈ Set.Icc ((402755033013 : ℝ) / 80000000000) ((485510066029 : ℝ) / 80000000000)

def cell5x (x : Fin 3 → ℝ) : Prop :=
  x 0 ∈ Set.Icc ((404359033013 : ℝ) / 80000000000) ((485510066029 : ℝ) / 80000000000) ∧
  x 1 ∈ Set.Icc (4 : ℝ) ((1611020132059 : ℝ) / 320000000000) ∧
  x 2 ∈ Set.Icc (4 : ℝ) ((1611020132059 : ℝ) / 320000000000)

def cell6x (x : Fin 3 → ℝ) : Prop :=
  x 0 ∈ Set.Icc ((40401 : ℝ) / 10000) ((1617436132059 : ℝ) / 320000000000) ∧
  x 1 ∈ Set.Icc ((361377516507 : ℝ) / 80000000000) ((1611020132059 : ℝ) / 320000000000) ∧
  x 2 ∈ Set.Icc (4 : ℝ) ((1611020132059 : ℝ) / 320000000000)

def cell7x (x : Fin 3 → ℝ) : Prop :=
  x 0 ∈ Set.Icc ((40401 : ℝ) / 10000) ((1617436132059 : ℝ) / 320000000000) ∧
  x 1 ∈ Set.Icc (4 : ℝ) ((144551006603 : ℝ) / 32000000000) ∧
  x 2 ∈ Set.Icc (4 : ℝ) ((1611020132059 : ℝ) / 320000000000)

/-! ## 2. Cover: the eight boxes tile `[A,B] × [C,B] × [C,B]` -/

theorem cover8 (x : Fin 3 → ℝ)
    (h0 : x 0 ∈ Set.Icc ((40401 : ℝ) / 10000) ((485510066029 : ℝ) / 80000000000))
    (h1 : x 1 ∈ Set.Icc (4 : ℝ) ((485510066029 : ℝ) / 80000000000))
    (h2 : x 2 ∈ Set.Icc (4 : ℝ) ((485510066029 : ℝ) / 80000000000)) :
    cell0x x ∨ cell1x x ∨ cell2x x ∨ cell3x x ∨ cell4x x ∨ cell5x x ∨ cell6x x ∨
      cell7x x := by
  have hM : (402755033013 : ℝ) / 80000000000 < (1611020132059 : ℝ) / 320000000000 := by
    norm_num
  have hM4 : (404359033013 : ℝ) / 80000000000 < (1617436132059 : ℝ) / 320000000000 := by
    norm_num
  have hX15 : (147824588023 : ℝ) / 32000000000 < (184780735029 : ℝ) / 40000000000 := by
    norm_num
  have hX35 : (757106009031 : ℝ) / 160000000000 < (94638251129 : ℝ) / 20000000000 := by
    norm_num
  have hX56 : (361377516507 : ℝ) / 80000000000 < (144551006603 : ℝ) / 32000000000 := by
    norm_num
  by_cases hx6 : (402755033013 : ℝ) / 80000000000 ≤ x 2
  · by_cases hx5 : (402755033013 : ℝ) / 80000000000 ≤ x 1
    · exact Or.inl ⟨h0, ⟨hx5, h1.2⟩, ⟨hx6, h2.2⟩⟩
    · have hx5' : x 1 ≤ (1611020132059 : ℝ) / 320000000000 := by
        have : x 1 < (402755033013 : ℝ) / 80000000000 := not_le.mp hx5
        linarith
      by_cases hx4 : (757106009031 : ℝ) / 160000000000 ≤ x 0
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hx4, h0.2⟩, ⟨h1.1, hx5'⟩, ⟨hx6, h2.2⟩⟩)))
      · have hx4' : x 0 ≤ (94638251129 : ℝ) / 20000000000 := by
          have : x 0 < (757106009031 : ℝ) / 160000000000 := not_le.mp hx4
          linarith
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨h0.1, hx4'⟩, ⟨h1.1, hx5'⟩, ⟨hx6, h2.2⟩⟩))))
  · have hx6' : x 2 ≤ (1611020132059 : ℝ) / 320000000000 := by
      have : x 2 < (402755033013 : ℝ) / 80000000000 := not_le.mp hx6
      linarith
    by_cases hx5 : (402755033013 : ℝ) / 80000000000 ≤ x 1
    · by_cases hx4 : x 0 ≤ (184780735029 : ℝ) / 40000000000
      · exact Or.inr (Or.inr (Or.inl ⟨⟨h0.1, hx4⟩, ⟨hx5, h1.2⟩, ⟨h2.1, hx6'⟩⟩))
      · have hx4' : (147824588023 : ℝ) / 32000000000 ≤ x 0 := by
          have : (184780735029 : ℝ) / 40000000000 < x 0 := not_le.mp hx4
          linarith
        exact Or.inr (Or.inl ⟨⟨hx4', h0.2⟩, ⟨hx5, h1.2⟩, ⟨h2.1, hx6'⟩⟩)
    · have hx5' : x 1 ≤ (1611020132059 : ℝ) / 320000000000 := by
        have : x 1 < (402755033013 : ℝ) / 80000000000 := not_le.mp hx5
        linarith
      by_cases hx4 : (404359033013 : ℝ) / 80000000000 ≤ x 0
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hx4, h0.2⟩, ⟨h1.1, hx5'⟩, ⟨h2.1, hx6'⟩⟩)))))
      · have hx4' : x 0 ≤ (1617436132059 : ℝ) / 320000000000 := by
          have : x 0 < (404359033013 : ℝ) / 80000000000 := not_le.mp hx4
          linarith
        by_cases hx5u : (361377516507 : ℝ) / 80000000000 ≤ x 1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨h0.1, hx4'⟩, ⟨hx5u, hx5'⟩, ⟨h2.1, hx6'⟩⟩))))))
        · have hx5u' : x 1 ≤ (144551006603 : ℝ) / 32000000000 := by
            have : x 1 < (361377516507 : ℝ) / 80000000000 := not_le.mp hx5u
            linarith
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨⟨h0.1, hx4'⟩, ⟨h1.1, hx5u'⟩, ⟨h2.1, hx6'⟩⟩)))))))

/-! ## 3. `hrest` from the seven sibling roots -/

theorem hrest_cells7
    (h2r : ∀ x : Fin 3 → ℝ, cell2x x → 0 < f263 x)
    (h4r : ∀ x : Fin 3 → ℝ, cell4x x → 0 < f263 x)
    (h5r : ∀ x : Fin 3 → ℝ, cell5x x → 0 < f263 x)
    (h6r : ∀ x : Fin 3 → ℝ, cell6x x → 0 < f263 x)
    (h7r : ∀ x : Fin 3 → ℝ, cell7x x → 0 < f263 x) :
    ∀ y4 y5 y6 : ℝ, (2.01 : ℝ) ≤ y4 → y4 ≤ 2 * hminus →
      2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      ¬ inCell0 y4 y5 y6 → 0 < pc3 y4 y5 y6 := by
  intro y4 y5 y6 hy4 hy4' hy5 hy5' hy6 hy6' _
  have hp4 : 0 < y4 := by linarith
  have hp5 : 0 < y5 := by linarith
  have hp6 : 0 < y6 := by linarith
  have h2h := two_hminus_bounds_tight18
  have h4c : y4 ≤ 2.463508844180643489 := le_trans hy4' h2h.2
  have h5c : y5 ≤ 2.463508844180643489 := le_trans hy5' h2h.2
  have h6c : y6 ≤ 2.463508844180643489 := le_trans hy6' h2h.2
  have hB : (2.463508844180643489 : ℝ) ^ 2 ≤ (485510066029 : ℝ) / 80000000000 := by
    norm_num
  have hx0lo : (40401 : ℝ) / 10000 ≤ y4 * y4 := by nlinarith
  have hx0hi : y4 * y4 ≤ (485510066029 : ℝ) / 80000000000 := by nlinarith
  have hx1lo : (4 : ℝ) ≤ y5 * y5 := by nlinarith
  have hx1hi : y5 * y5 ≤ (485510066029 : ℝ) / 80000000000 := by nlinarith
  have hx2lo : (4 : ℝ) ≤ y6 * y6 := by nlinarith
  have hx2hi : y6 * y6 ≤ (485510066029 : ℝ) / 80000000000 := by nlinarith
  have hx0 : (![y4 * y4, y5 * y5, y6 * y6] : Fin 3 → ℝ) 0 ∈
      Set.Icc ((40401 : ℝ) / 10000) ((485510066029 : ℝ) / 80000000000) :=
    ⟨hx0lo, hx0hi⟩
  have hx1 : (![y4 * y4, y5 * y5, y6 * y6] : Fin 3 → ℝ) 1 ∈
      Set.Icc (4 : ℝ) ((485510066029 : ℝ) / 80000000000) :=
    ⟨hx1lo, hx1hi⟩
  have hx2 : (![y4 * y4, y5 * y5, y6 * y6] : Fin 3 → ℝ) 2 ∈
      Set.Icc (4 : ℝ) ((485510066029 : ℝ) / 80000000000) :=
    ⟨hx2lo, hx2hi⟩
  have hcov := cover8 ![y4 * y4, y5 * y5, y6 * y6] hx0 hx1 hx2
  rw [wt0_pc3_eq_f263 y4 y5 y6 hp4 hp5 hp6]
  rcases hcov with h | h | h | h | h | h | h | h
  · exact cell0_hcell0 _ h
  · exact cell1_hcell _ h
  · exact h2r _ h
  · exact cell3_hcell _ h
  · exact h4r _ h
  · exact h5r _ h
  · exact h6r _ h
  · exact h7r _ h

/-! ## 4. The bank, conditional on the five blocked cell roots -/

theorem nliCell3QZECFICwt0_cells7
    (h2r : ∀ x : Fin 3 → ℝ, cell2x x → 0 < f263 x)
    (h4r : ∀ x : Fin 3 → ℝ, cell4x x → 0 < f263 x)
    (h5r : ∀ x : Fin 3 → ℝ, cell5x x → 0 < f263 x)
    (h6r : ∀ x : Fin 3 → ℝ, cell6x x → 0 < f263 x)
    (h7r : ∀ x : Fin 3 → ℝ, cell7x x → 0 < f263 x) :
    bank_QZECFICwt0 := by
  intro y1 y2 y3 y4 y5 y6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  obtain rfl : y1 = 1 := le_antisymm h1' h1
  obtain rfl : y2 = 1 := le_antisymm h2' h2
  obtain rfl : y3 = 1 := le_antisymm h3' h3
  rw [nb18_indep]
  by_cases hc : inCell0 y4 y5 y6
  · rw [wt0_pc3_eq_f263 y4 y5 y6 (by linarith) (by linarith) (by linarith)]
    exact cell0_hcell0 _ hc
  · exact hrest_cells7 h2r h4r h5r h6r h7r y4 y5 y6 h4 h4' h5 h5' h6 h6' hc

#print axioms cover8
#print axioms hrest_cells7
#print axioms nliCell3QZECFICwt0_cells7

end Wt0Sib7
end Kepler.Text.TaylorSecond
