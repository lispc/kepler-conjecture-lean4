/-
wt0 cell0 glue — lane `wt0-cell-80-w1`.

Each glue node is one 1-D split of the cell0 bisection tree: the parent box is
the union of the two children boxes (verified from `cell0_tree80.json`), so the
parent's `f263`-positivity follows from the children's.  No arithmetic.
-/
import Kepler.Text.TaylorSecond.Wt0W.Cell0Passes1
import Kepler.Text.TaylorSecond.Wt0W.Cell0Passes2
import Kepler.Text.TaylorSecond.Wt0W.Cell0Passes3
import Kepler.Text.TaylorSecond.Wt0W.Cell0Passes4

namespace Kepler.Text.TaylorSecond
namespace Wt0Cell80

open Kepler.Text
open HOL2
open Wt0Jet
open NLI2
open Wt0GI
open Wt0GILeaf
open Wt0Cell

set_option autoImplicit false


/-- glue `7` (axis x5): box of `8` ∪ box of `9`. -/
noncomputable def G7Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G7Hi : Fin 3 → ℝ := ![((2747966066029 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000), ((423443791267 : ℝ) / 80000000000)]
def G7Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G7Lo k) (G7Hi k)}

theorem glue7
    (h1 : ∀ x ∈ P0Box, 0 < f263 x)
    (h2 : ∀ x ∈ P1Box, 0 < f263 x) :
    ∀ x ∈ G7Box, 0 < f263 x := by
  intro x hx
  simp only [G7Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((20654970607 : ℝ) / 4000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G7Lo, G7Hi, P0LoR, P0HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((20654970607 : ℝ) / 4000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G7Lo, G7Hi, P1LoR, P1HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `10` (axis x5): box of `11` ∪ box of `12`. -/
noncomputable def G10Lo : Fin 3 → ℝ := ![((2747966066029 : ℝ) / 640000000000), ((402755033013 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G10Hi : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000), ((423443791267 : ℝ) / 80000000000)]
def G10Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G10Lo k) (G10Hi k)}

theorem glue10
    (h1 : ∀ x ∈ P2Box, 0 < f263 x)
    (h2 : ∀ x ∈ P3Box, 0 < f263 x) :
    ∀ x ∈ G10Box, 0 < f263 x := by
  intro x hx
  simp only [G10Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((20654970607 : ℝ) / 4000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G10Lo, G10Hi, P2LoR, P2HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((20654970607 : ℝ) / 4000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G10Lo, G10Hi, P3LoR, P3HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `6` (axis x4): box of `7` ∪ box of `10`. -/
noncomputable def G6Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G6Hi : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000), ((423443791267 : ℝ) / 80000000000)]
def G6Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G6Lo k) (G6Hi k)}

theorem glue6
    (h1 : ∀ x ∈ G7Box, 0 < f263 x)
    (h2 : ∀ x ∈ G10Box, 0 < f263 x) :
    ∀ x ∈ G6Box, 0 < f263 x := by
  intro x hx
  simp only [G6Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((2747966066029 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G6Lo, G6Hi, G7Lo, G7Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2747966066029 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G6Lo, G6Hi, G10Lo, G10Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `13` (axis x4): box of `14` ∪ box of `15`. -/
noncomputable def G13Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), ((423443791267 : ℝ) / 80000000000)]
noncomputable def G13Hi : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G13Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G13Lo k) (G13Hi k)}

theorem glue13
    (h1 : ∀ x ∈ P4Box, 0 < f263 x)
    (h2 : ∀ x ∈ P5Box, 0 < f263 x) :
    ∀ x ∈ G13Box, 0 < f263 x := by
  intro x hx
  simp only [G13Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((2747966066029 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G13Lo, G13Hi, P4LoR, P4HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2747966066029 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G13Lo, G13Hi, P5LoR, P5HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `5` (axis x6): box of `6` ∪ box of `13`. -/
noncomputable def G5Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G5Hi : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G5Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G5Lo k) (G5Hi k)}

theorem glue5
    (h1 : ∀ x ∈ G6Box, 0 < f263 x)
    (h2 : ∀ x ∈ G13Box, 0 < f263 x) :
    ∀ x ∈ G5Box, 0 < f263 x := by
  intro x hx
  simp only [G5Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G5Lo, G5Hi, G6Lo, G6Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G5Lo, G5Hi, G13Lo, G13Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `16` (axis x6): box of `17` ∪ box of `18`. -/
noncomputable def G16Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((423443791267 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G16Hi : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G16Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G16Lo k) (G16Hi k)}

theorem glue16
    (h1 : ∀ x ∈ P6Box, 0 < f263 x)
    (h2 : ∀ x ∈ P7Box, 0 < f263 x) :
    ∀ x ∈ G16Box, 0 < f263 x := by
  intro x hx
  simp only [G16Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G16Lo, G16Hi, P6LoR, P6HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G16Lo, G16Hi, P7LoR, P7HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `4` (axis x5): box of `5` ∪ box of `16`. -/
noncomputable def G4Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G4Hi : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G4Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G4Lo k) (G4Hi k)}

theorem glue4
    (h1 : ∀ x ∈ G5Box, 0 < f263 x)
    (h2 : ∀ x ∈ G16Box, 0 < f263 x) :
    ∀ x ∈ G4Box, 0 < f263 x := by
  intro x hx
  simp only [G4Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G4Lo, G4Hi, G5Lo, G5Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G4Lo, G4Hi, G16Lo, G16Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `20` (axis x6): box of `21` ∪ box of `22`. -/
noncomputable def G20Lo : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((402755033013 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G20Hi : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((423443791267 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G20Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G20Lo k) (G20Hi k)}

theorem glue20
    (h1 : ∀ x ∈ P8Box, 0 < f263 x)
    (h2 : ∀ x ∈ P9Box, 0 < f263 x) :
    ∀ x ∈ G20Box, 0 < f263 x := by
  intro x hx
  simp only [G20Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G20Lo, G20Hi, P8LoR, P8HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G20Lo, G20Hi, P9LoR, P9HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `23` (axis x6): box of `24` ∪ box of `25`. -/
noncomputable def G23Lo : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G23Hi : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G23Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G23Lo k) (G23Hi k)}

theorem glue23
    (h1 : ∀ x ∈ P10Box, 0 < f263 x)
    (h2 : ∀ x ∈ P11Box, 0 < f263 x) :
    ∀ x ∈ G23Box, 0 < f263 x := by
  intro x hx
  simp only [G23Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G23Lo, G23Hi, P10LoR, P10HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G23Lo, G23Hi, P11LoR, P11HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `19` (axis x5): box of `20` ∪ box of `23`. -/
noncomputable def G19Lo : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((402755033013 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G19Hi : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G19Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G19Lo k) (G19Hi k)}

theorem glue19
    (h1 : ∀ x ∈ G20Box, 0 < f263 x)
    (h2 : ∀ x ∈ G23Box, 0 < f263 x) :
    ∀ x ∈ G19Box, 0 < f263 x := by
  intro x hx
  simp only [G19Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G19Lo, G19Hi, G20Lo, G20Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G19Lo, G19Hi, G23Lo, G23Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `3` (axis x4): box of `4` ∪ box of `19`. -/
noncomputable def G3Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G3Hi : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G3Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G3Lo k) (G3Hi k)}

theorem glue3
    (h1 : ∀ x ∈ G4Box, 0 < f263 x)
    (h2 : ∀ x ∈ G19Box, 0 < f263 x) :
    ∀ x ∈ G3Box, 0 < f263 x := by
  intro x hx
  simp only [G3Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1455134066029 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G3Lo, G3Hi, G4Lo, G4Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1455134066029 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G3Lo, G3Hi, G19Lo, G19Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `29` (axis x4): box of `30` ∪ box of `31`. -/
noncomputable def G29Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G29Hi : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000), ((18592852311 : ℝ) / 3200000000)]
def G29Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G29Lo k) (G29Hi k)}

theorem glue29
    (h1 : ∀ x ∈ P12Box, 0 < f263 x)
    (h2 : ∀ x ∈ P13Box, 0 < f263 x) :
    ∀ x ∈ G29Box, 0 < f263 x := by
  intro x hx
  simp only [G29Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((2747966066029 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G29Lo, G29Hi, P12LoR, P12HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2747966066029 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G29Lo, G29Hi, P13LoR, P13HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `32` (axis x4): box of `33` ∪ box of `34`. -/
noncomputable def G32Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G32Hi : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G32Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G32Lo k) (G32Hi k)}

theorem glue32
    (h1 : ∀ x ∈ P14Box, 0 < f263 x)
    (h2 : ∀ x ∈ P15Box, 0 < f263 x) :
    ∀ x ∈ G32Box, 0 < f263 x := by
  intro x hx
  simp only [G32Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((2747966066029 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G32Lo, G32Hi, P14LoR, P14HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2747966066029 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G32Lo, G32Hi, P15LoR, P15HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `28` (axis x6): box of `29` ∪ box of `32`. -/
noncomputable def G28Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G28Hi : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G28Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G28Lo k) (G28Hi k)}

theorem glue28
    (h1 : ∀ x ∈ G29Box, 0 < f263 x)
    (h2 : ∀ x ∈ G32Box, 0 < f263 x) :
    ∀ x ∈ G28Box, 0 < f263 x := by
  intro x hx
  simp only [G28Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G28Lo, G28Hi, G29Lo, G29Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G28Lo, G28Hi, G32Lo, G32Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `35` (axis x6): box of `36` ∪ box of `37`. -/
noncomputable def G35Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((423443791267 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G35Hi : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G35Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G35Lo k) (G35Hi k)}

theorem glue35
    (h1 : ∀ x ∈ P16Box, 0 < f263 x)
    (h2 : ∀ x ∈ P17Box, 0 < f263 x) :
    ∀ x ∈ G35Box, 0 < f263 x := by
  intro x hx
  simp only [G35Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G35Lo, G35Hi, P16LoR, P16HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G35Lo, G35Hi, P17LoR, P17HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `27` (axis x5): box of `28` ∪ box of `35`. -/
noncomputable def G27Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G27Hi : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G27Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G27Lo k) (G27Hi k)}

theorem glue27
    (h1 : ∀ x ∈ G28Box, 0 < f263 x)
    (h2 : ∀ x ∈ G35Box, 0 < f263 x) :
    ∀ x ∈ G27Box, 0 < f263 x := by
  intro x hx
  simp only [G27Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G27Lo, G27Hi, G28Lo, G28Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G27Lo, G27Hi, G35Lo, G35Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `39` (axis x6): box of `40` ∪ box of `41`. -/
noncomputable def G39Lo : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((402755033013 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G39Hi : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((423443791267 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G39Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G39Lo k) (G39Hi k)}

theorem glue39
    (h1 : ∀ x ∈ P18Box, 0 < f263 x)
    (h2 : ∀ x ∈ P19Box, 0 < f263 x) :
    ∀ x ∈ G39Box, 0 < f263 x := by
  intro x hx
  simp only [G39Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G39Lo, G39Hi, P18LoR, P18HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G39Lo, G39Hi, P19LoR, P19HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `42` (axis x6): box of `43` ∪ box of `44`. -/
noncomputable def G42Lo : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G42Hi : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G42Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G42Lo k) (G42Hi k)}

theorem glue42
    (h1 : ∀ x ∈ P20Box, 0 < f263 x)
    (h2 : ∀ x ∈ P21Box, 0 < f263 x) :
    ∀ x ∈ G42Box, 0 < f263 x := by
  intro x hx
  simp only [G42Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G42Lo, G42Hi, P20LoR, P20HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G42Lo, G42Hi, P21LoR, P21HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `38` (axis x5): box of `39` ∪ box of `42`. -/
noncomputable def G38Lo : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((402755033013 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G38Hi : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G38Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G38Lo k) (G38Hi k)}

theorem glue38
    (h1 : ∀ x ∈ G39Box, 0 < f263 x)
    (h2 : ∀ x ∈ G42Box, 0 < f263 x) :
    ∀ x ∈ G38Box, 0 < f263 x := by
  intro x hx
  simp only [G38Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G38Lo, G38Hi, G39Lo, G39Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G38Lo, G38Hi, G42Lo, G42Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `26` (axis x4): box of `27` ∪ box of `38`. -/
noncomputable def G26Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G26Hi : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G26Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G26Lo k) (G26Hi k)}

theorem glue26
    (h1 : ∀ x ∈ G27Box, 0 < f263 x)
    (h2 : ∀ x ∈ G38Box, 0 < f263 x) :
    ∀ x ∈ G26Box, 0 < f263 x := by
  intro x hx
  simp only [G26Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1455134066029 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G26Lo, G26Hi, G27Lo, G27Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1455134066029 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G26Lo, G26Hi, G38Lo, G38Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `2` (axis x6): box of `3` ∪ box of `26`. -/
noncomputable def G2Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G2Hi : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G2Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G2Lo k) (G2Hi k)}

theorem glue2
    (h1 : ∀ x ∈ G3Box, 0 < f263 x)
    (h2 : ∀ x ∈ G26Box, 0 < f263 x) :
    ∀ x ∈ G2Box, 0 < f263 x := by
  intro x hx
  simp only [G2Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((444132549521 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G2Lo, G2Hi, G3Lo, G3Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((444132549521 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G2Lo, G2Hi, G26Lo, G26Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `49` (axis x4): box of `50` ∪ box of `51`. -/
noncomputable def G49Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((444132549521 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G49Hi : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000), ((423443791267 : ℝ) / 80000000000)]
def G49Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G49Lo k) (G49Hi k)}

theorem glue49
    (h1 : ∀ x ∈ P22Box, 0 < f263 x)
    (h2 : ∀ x ∈ P23Box, 0 < f263 x) :
    ∀ x ∈ G49Box, 0 < f263 x := by
  intro x hx
  simp only [G49Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((2747966066029 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G49Lo, G49Hi, P22LoR, P22HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2747966066029 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G49Lo, G49Hi, P23LoR, P23HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `48` (axis x6): box of `49` ∪ box of `52`. -/
noncomputable def G48Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((444132549521 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G48Hi : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000), ((444132549521 : ℝ) / 80000000000)]
def G48Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G48Lo k) (G48Hi k)}

theorem glue48
    (h1 : ∀ x ∈ G49Box, 0 < f263 x)
    (h2 : ∀ x ∈ P24Box, 0 < f263 x) :
    ∀ x ∈ G48Box, 0 < f263 x := by
  intro x hx
  simp only [G48Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G48Lo, G48Hi, G49Lo, G49Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G48Lo, G48Hi, P24LoR, P24HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `54` (axis x4): box of `55` ∪ box of `56`. -/
noncomputable def G54Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((18592852311 : ℝ) / 3200000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G54Hi : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000), ((423443791267 : ℝ) / 80000000000)]
def G54Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G54Lo k) (G54Hi k)}

theorem glue54
    (h1 : ∀ x ∈ P25Box, 0 < f263 x)
    (h2 : ∀ x ∈ P26Box, 0 < f263 x) :
    ∀ x ∈ G54Box, 0 < f263 x := by
  intro x hx
  simp only [G54Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((2747966066029 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G54Lo, G54Hi, P25LoR, P25HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2747966066029 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G54Lo, G54Hi, P26LoR, P26HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `57` (axis x4): box of `58` ∪ box of `59`. -/
noncomputable def G57Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((18592852311 : ℝ) / 3200000000), ((423443791267 : ℝ) / 80000000000)]
noncomputable def G57Hi : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G57Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G57Lo k) (G57Hi k)}

theorem glue57
    (h1 : ∀ x ∈ P27Box, 0 < f263 x)
    (h2 : ∀ x ∈ P28Box, 0 < f263 x) :
    ∀ x ∈ G57Box, 0 < f263 x := by
  intro x hx
  simp only [G57Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((2747966066029 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G57Lo, G57Hi, P27LoR, P27HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2747966066029 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G57Lo, G57Hi, P28LoR, P28HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `53` (axis x6): box of `54` ∪ box of `57`. -/
noncomputable def G53Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((18592852311 : ℝ) / 3200000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G53Hi : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G53Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G53Lo k) (G53Hi k)}

theorem glue53
    (h1 : ∀ x ∈ G54Box, 0 < f263 x)
    (h2 : ∀ x ∈ G57Box, 0 < f263 x) :
    ∀ x ∈ G53Box, 0 < f263 x := by
  intro x hx
  simp only [G53Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G53Lo, G53Hi, G54Lo, G54Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G53Lo, G53Hi, G57Lo, G57Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `47` (axis x5): box of `48` ∪ box of `53`. -/
noncomputable def G47Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((444132549521 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G47Hi : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G47Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G47Lo k) (G47Hi k)}

theorem glue47
    (h1 : ∀ x ∈ G48Box, 0 < f263 x)
    (h2 : ∀ x ∈ G53Box, 0 < f263 x) :
    ∀ x ∈ G47Box, 0 < f263 x := by
  intro x hx
  simp only [G47Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G47Lo, G47Hi, G48Lo, G48Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G47Lo, G47Hi, G53Lo, G53Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `61` (axis x6): box of `62` ∪ box of `63`. -/
noncomputable def G61Lo : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G61Hi : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((18592852311 : ℝ) / 3200000000), ((444132549521 : ℝ) / 80000000000)]
def G61Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G61Lo k) (G61Hi k)}

theorem glue61
    (h1 : ∀ x ∈ P29Box, 0 < f263 x)
    (h2 : ∀ x ∈ P30Box, 0 < f263 x) :
    ∀ x ∈ G61Box, 0 < f263 x := by
  intro x hx
  simp only [G61Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G61Lo, G61Hi, P29LoR, P29HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G61Lo, G61Hi, P30LoR, P30HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `64` (axis x6): box of `65` ∪ box of `66`. -/
noncomputable def G64Lo : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G64Hi : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G64Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G64Lo k) (G64Hi k)}

theorem glue64
    (h1 : ∀ x ∈ P31Box, 0 < f263 x)
    (h2 : ∀ x ∈ P32Box, 0 < f263 x) :
    ∀ x ∈ G64Box, 0 < f263 x := by
  intro x hx
  simp only [G64Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G64Lo, G64Hi, P31LoR, P31HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G64Lo, G64Hi, P32LoR, P32HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `60` (axis x5): box of `61` ∪ box of `64`. -/
noncomputable def G60Lo : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G60Hi : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G60Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G60Lo k) (G60Hi k)}

theorem glue60
    (h1 : ∀ x ∈ G61Box, 0 < f263 x)
    (h2 : ∀ x ∈ G64Box, 0 < f263 x) :
    ∀ x ∈ G60Box, 0 < f263 x := by
  intro x hx
  simp only [G60Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G60Lo, G60Hi, G61Lo, G61Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G60Lo, G60Hi, G64Lo, G64Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `46` (axis x4): box of `47` ∪ box of `60`. -/
noncomputable def G46Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((444132549521 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G46Hi : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G46Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G46Lo k) (G46Hi k)}

theorem glue46
    (h1 : ∀ x ∈ G47Box, 0 < f263 x)
    (h2 : ∀ x ∈ G60Box, 0 < f263 x) :
    ∀ x ∈ G46Box, 0 < f263 x := by
  intro x hx
  simp only [G46Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1455134066029 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G46Lo, G46Hi, G47Lo, G47Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1455134066029 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G46Lo, G46Hi, G60Lo, G60Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `69` (axis x6): box of `70` ∪ box of `71`. -/
noncomputable def G69Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((444132549521 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G69Hi : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000), ((485510066029 : ℝ) / 80000000000)]
def G69Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G69Lo k) (G69Hi k)}

theorem glue69
    (h1 : ∀ x ∈ P33Box, 0 < f263 x)
    (h2 : ∀ x ∈ P34Box, 0 < f263 x) :
    ∀ x ∈ G69Box, 0 < f263 x := by
  intro x hx
  simp only [G69Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G69Lo, G69Hi, P33LoR, P33HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G69Lo, G69Hi, P34LoR, P34HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `72` (axis x6): box of `73` ∪ box of `74`. -/
noncomputable def G72Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((18592852311 : ℝ) / 3200000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G72Hi : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G72Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G72Lo k) (G72Hi k)}

theorem glue72
    (h1 : ∀ x ∈ P35Box, 0 < f263 x)
    (h2 : ∀ x ∈ P36Box, 0 < f263 x) :
    ∀ x ∈ G72Box, 0 < f263 x := by
  intro x hx
  simp only [G72Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G72Lo, G72Hi, P35LoR, P35HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G72Lo, G72Hi, P36LoR, P36HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `68` (axis x5): box of `69` ∪ box of `72`. -/
noncomputable def G68Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((444132549521 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G68Hi : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G68Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G68Lo k) (G68Hi k)}

theorem glue68
    (h1 : ∀ x ∈ G69Box, 0 < f263 x)
    (h2 : ∀ x ∈ G72Box, 0 < f263 x) :
    ∀ x ∈ G68Box, 0 < f263 x := by
  intro x hx
  simp only [G68Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G68Lo, G68Hi, G69Lo, G69Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G68Lo, G68Hi, G72Lo, G72Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `76` (axis x6): box of `77` ∪ box of `78`. -/
noncomputable def G76Lo : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G76Hi : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((18592852311 : ℝ) / 3200000000), ((485510066029 : ℝ) / 80000000000)]
def G76Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G76Lo k) (G76Hi k)}

theorem glue76
    (h1 : ∀ x ∈ P37Box, 0 < f263 x)
    (h2 : ∀ x ∈ P38Box, 0 < f263 x) :
    ∀ x ∈ G76Box, 0 < f263 x := by
  intro x hx
  simp only [G76Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G76Lo, G76Hi, P37LoR, P37HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G76Lo, G76Hi, P38LoR, P38HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `81` (axis x4): box of `82` ∪ box of `83`. -/
noncomputable def G81Lo : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G81Hi : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G81Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G81Lo k) (G81Hi k)}

theorem glue81
    (h1 : ∀ x ∈ P40Box, 0 < f263 x)
    (h2 : ∀ x ∈ P41Box, 0 < f263 x) :
    ∀ x ∈ G81Box, 0 < f263 x := by
  intro x hx
  simp only [G81Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3072570198087 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G81Lo, G81Hi, P40LoR, P40HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3072570198087 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G81Lo, G81Hi, P41LoR, P41HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `79` (axis x6): box of `80` ∪ box of `81`. -/
noncomputable def G79Lo : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G79Hi : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G79Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G79Lo k) (G79Hi k)}

theorem glue79
    (h1 : ∀ x ∈ P39Box, 0 < f263 x)
    (h2 : ∀ x ∈ G81Box, 0 < f263 x) :
    ∀ x ∈ G79Box, 0 < f263 x := by
  intro x hx
  simp only [G79Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G79Lo, G79Hi, P39LoR, P39HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G79Lo, G79Hi, G81Lo, G81Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `75` (axis x5): box of `76` ∪ box of `79`. -/
noncomputable def G75Lo : Fin 3 → ℝ := ![((1455134066029 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G75Hi : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G75Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G75Lo k) (G75Hi k)}

theorem glue75
    (h1 : ∀ x ∈ G76Box, 0 < f263 x)
    (h2 : ∀ x ∈ G79Box, 0 < f263 x) :
    ∀ x ∈ G75Box, 0 < f263 x := by
  intro x hx
  simp only [G75Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G75Lo, G75Hi, G76Lo, G76Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G75Lo, G75Hi, G79Lo, G79Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `67` (axis x4): box of `68` ∪ box of `75`. -/
noncomputable def G67Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((444132549521 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G67Hi : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G67Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G67Lo k) (G67Hi k)}

theorem glue67
    (h1 : ∀ x ∈ G68Box, 0 < f263 x)
    (h2 : ∀ x ∈ G75Box, 0 < f263 x) :
    ∀ x ∈ G67Box, 0 < f263 x := by
  intro x hx
  simp only [G67Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1455134066029 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G67Lo, G67Hi, G68Lo, G68Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1455134066029 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G67Lo, G67Hi, G75Lo, G75Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `45` (axis x6): box of `46` ∪ box of `67`. -/
noncomputable def G45Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((444132549521 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G45Hi : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G45Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G45Lo k) (G45Hi k)}

theorem glue45
    (h1 : ∀ x ∈ G46Box, 0 < f263 x)
    (h2 : ∀ x ∈ G67Box, 0 < f263 x) :
    ∀ x ∈ G45Box, 0 < f263 x := by
  intro x hx
  simp only [G45Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((444132549521 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G45Lo, G45Hi, G46Lo, G46Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((444132549521 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G45Lo, G45Hi, G67Lo, G67Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `1` (axis x5): box of `2` ∪ box of `45`. -/
noncomputable def G1Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G1Hi : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G1Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G1Lo k) (G1Hi k)}

theorem glue1
    (h1 : ∀ x ∈ G2Box, 0 < f263 x)
    (h2 : ∀ x ∈ G45Box, 0 < f263 x) :
    ∀ x ∈ G1Box, 0 < f263 x := by
  intro x hx
  simp only [G1Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((444132549521 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G1Lo, G1Hi, G2Lo, G2Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((444132549521 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G1Lo, G1Hi, G45Lo, G45Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `88` (axis x6): box of `89` ∪ box of `90`. -/
noncomputable def G88Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((402755033013 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G88Hi : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G88Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G88Lo k) (G88Hi k)}

theorem glue88
    (h1 : ∀ x ∈ P42Box, 0 < f263 x)
    (h2 : ∀ x ∈ P43Box, 0 < f263 x) :
    ∀ x ∈ G88Box, 0 < f263 x := by
  intro x hx
  simp only [G88Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G88Lo, G88Hi, P42LoR, P42HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G88Lo, G88Hi, P43LoR, P43HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `91` (axis x6): box of `92` ∪ box of `93`. -/
noncomputable def G91Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((423443791267 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G91Hi : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G91Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G91Lo k) (G91Hi k)}

theorem glue91
    (h1 : ∀ x ∈ P44Box, 0 < f263 x)
    (h2 : ∀ x ∈ P45Box, 0 < f263 x) :
    ∀ x ∈ G91Box, 0 < f263 x := by
  intro x hx
  simp only [G91Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G91Lo, G91Hi, P44LoR, P44HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G91Lo, G91Hi, P45LoR, P45HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `87` (axis x5): box of `88` ∪ box of `91`. -/
noncomputable def G87Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((402755033013 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G87Hi : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G87Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G87Lo k) (G87Hi k)}

theorem glue87
    (h1 : ∀ x ∈ G88Box, 0 < f263 x)
    (h2 : ∀ x ∈ G91Box, 0 < f263 x) :
    ∀ x ∈ G87Box, 0 < f263 x := by
  intro x hx
  simp only [G87Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G87Lo, G87Hi, G88Lo, G88Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G87Lo, G87Hi, G91Lo, G91Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `95` (axis x6): box of `96` ∪ box of `97`. -/
noncomputable def G95Lo : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((402755033013 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G95Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((423443791267 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G95Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G95Lo k) (G95Hi k)}

theorem glue95
    (h1 : ∀ x ∈ P46Box, 0 < f263 x)
    (h2 : ∀ x ∈ P47Box, 0 < f263 x) :
    ∀ x ∈ G95Box, 0 < f263 x := by
  intro x hx
  simp only [G95Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G95Lo, G95Hi, P46LoR, P46HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G95Lo, G95Hi, P47LoR, P47HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `98` (axis x6): box of `99` ∪ box of `100`. -/
noncomputable def G98Lo : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G98Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G98Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G98Lo k) (G98Hi k)}

theorem glue98
    (h1 : ∀ x ∈ P48Box, 0 < f263 x)
    (h2 : ∀ x ∈ P49Box, 0 < f263 x) :
    ∀ x ∈ G98Box, 0 < f263 x := by
  intro x hx
  simp only [G98Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G98Lo, G98Hi, P48LoR, P48HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G98Lo, G98Hi, P49LoR, P49HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `94` (axis x5): box of `95` ∪ box of `98`. -/
noncomputable def G94Lo : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((402755033013 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G94Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G94Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G94Lo k) (G94Hi k)}

theorem glue94
    (h1 : ∀ x ∈ G95Box, 0 < f263 x)
    (h2 : ∀ x ∈ G98Box, 0 < f263 x) :
    ∀ x ∈ G94Box, 0 < f263 x := by
  intro x hx
  simp only [G94Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G94Lo, G94Hi, G95Lo, G95Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G94Lo, G94Hi, G98Lo, G98Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `86` (axis x4): box of `87` ∪ box of `94`. -/
noncomputable def G86Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((402755033013 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G86Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G86Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G86Lo k) (G86Hi k)}

theorem glue86
    (h1 : ∀ x ∈ G87Box, 0 < f263 x)
    (h2 : ∀ x ∈ G94Box, 0 < f263 x) :
    ∀ x ∈ G86Box, 0 < f263 x := by
  intro x hx
  simp only [G86Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1779738198087 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G86Lo, G86Hi, G87Lo, G87Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1779738198087 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G86Lo, G86Hi, G94Lo, G94Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `103` (axis x6): box of `104` ∪ box of `105`. -/
noncomputable def G103Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((402755033013 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G103Hi : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G103Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G103Lo k) (G103Hi k)}

theorem glue103
    (h1 : ∀ x ∈ P50Box, 0 < f263 x)
    (h2 : ∀ x ∈ P51Box, 0 < f263 x) :
    ∀ x ∈ G103Box, 0 < f263 x := by
  intro x hx
  simp only [G103Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G103Lo, G103Hi, P50LoR, P50HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G103Lo, G103Hi, P51LoR, P51HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `106` (axis x6): box of `107` ∪ box of `108`. -/
noncomputable def G106Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((423443791267 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G106Hi : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G106Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G106Lo k) (G106Hi k)}

theorem glue106
    (h1 : ∀ x ∈ P52Box, 0 < f263 x)
    (h2 : ∀ x ∈ P53Box, 0 < f263 x) :
    ∀ x ∈ G106Box, 0 < f263 x := by
  intro x hx
  simp only [G106Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G106Lo, G106Hi, P52LoR, P52HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G106Lo, G106Hi, P53LoR, P53HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `102` (axis x5): box of `103` ∪ box of `106`. -/
noncomputable def G102Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((402755033013 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G102Hi : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G102Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G102Lo k) (G102Hi k)}

theorem glue102
    (h1 : ∀ x ∈ G103Box, 0 < f263 x)
    (h2 : ∀ x ∈ G106Box, 0 < f263 x) :
    ∀ x ∈ G102Box, 0 < f263 x := by
  intro x hx
  simp only [G102Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G102Lo, G102Hi, G103Lo, G103Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G102Lo, G102Hi, G106Lo, G106Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `112` (axis x4): box of `113` ∪ box of `114`. -/
noncomputable def G112Lo : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((402755033013 : ℝ) / 80000000000), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G112Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((423443791267 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G112Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G112Lo k) (G112Hi k)}

theorem glue112
    (h1 : ∀ x ∈ P55Box, 0 < f263 x)
    (h2 : ∀ x ∈ P56Box, 0 < f263 x) :
    ∀ x ∈ G112Box, 0 < f263 x := by
  intro x hx
  simp only [G112Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3721778462203 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G112Lo, G112Hi, P55LoR, P55HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3721778462203 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G112Lo, G112Hi, P56LoR, P56HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `110` (axis x6): box of `111` ∪ box of `112`. -/
noncomputable def G110Lo : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((402755033013 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G110Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((423443791267 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G110Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G110Lo k) (G110Hi k)}

theorem glue110
    (h1 : ∀ x ∈ P54Box, 0 < f263 x)
    (h2 : ∀ x ∈ G112Box, 0 < f263 x) :
    ∀ x ∈ G110Box, 0 < f263 x := by
  intro x hx
  simp only [G110Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G110Lo, G110Hi, P54LoR, P54HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G110Lo, G110Hi, G112Lo, G112Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `116` (axis x4): box of `117` ∪ box of `118`. -/
noncomputable def G116Lo : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G116Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), ((18592852311 : ℝ) / 3200000000)]
def G116Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G116Lo k) (G116Hi k)}

theorem glue116
    (h1 : ∀ x ∈ P57Box, 0 < f263 x)
    (h2 : ∀ x ∈ P58Box, 0 < f263 x) :
    ∀ x ∈ G116Box, 0 < f263 x := by
  intro x hx
  simp only [G116Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3721778462203 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G116Lo, G116Hi, P57LoR, P57HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3721778462203 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G116Lo, G116Hi, P58LoR, P58HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `119` (axis x4): box of `120` ∪ box of `121`. -/
noncomputable def G119Lo : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G119Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G119Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G119Lo k) (G119Hi k)}

theorem glue119
    (h1 : ∀ x ∈ P59Box, 0 < f263 x)
    (h2 : ∀ x ∈ P60Box, 0 < f263 x) :
    ∀ x ∈ G119Box, 0 < f263 x := by
  intro x hx
  simp only [G119Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3721778462203 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G119Lo, G119Hi, P59LoR, P59HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3721778462203 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G119Lo, G119Hi, P60LoR, P60HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `115` (axis x6): box of `116` ∪ box of `119`. -/
noncomputable def G115Lo : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G115Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G115Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G115Lo k) (G115Hi k)}

theorem glue115
    (h1 : ∀ x ∈ G116Box, 0 < f263 x)
    (h2 : ∀ x ∈ G119Box, 0 < f263 x) :
    ∀ x ∈ G115Box, 0 < f263 x := by
  intro x hx
  simp only [G115Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G115Lo, G115Hi, G116Lo, G116Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G115Lo, G115Hi, G119Lo, G119Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `109` (axis x5): box of `110` ∪ box of `115`. -/
noncomputable def G109Lo : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((402755033013 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G109Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G109Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G109Lo k) (G109Hi k)}

theorem glue109
    (h1 : ∀ x ∈ G110Box, 0 < f263 x)
    (h2 : ∀ x ∈ G115Box, 0 < f263 x) :
    ∀ x ∈ G109Box, 0 < f263 x := by
  intro x hx
  simp only [G109Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G109Lo, G109Hi, G110Lo, G110Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G109Lo, G109Hi, G115Lo, G115Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `101` (axis x4): box of `102` ∪ box of `109`. -/
noncomputable def G101Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((402755033013 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G101Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G101Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G101Lo k) (G101Hi k)}

theorem glue101
    (h1 : ∀ x ∈ G102Box, 0 < f263 x)
    (h2 : ∀ x ∈ G109Box, 0 < f263 x) :
    ∀ x ∈ G101Box, 0 < f263 x := by
  intro x hx
  simp only [G101Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1779738198087 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G101Lo, G101Hi, G102Lo, G102Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1779738198087 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G101Lo, G101Hi, G109Lo, G109Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `85` (axis x6): box of `86` ∪ box of `101`. -/
noncomputable def G85Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((402755033013 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G85Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G85Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G85Lo k) (G85Hi k)}

theorem glue85
    (h1 : ∀ x ∈ G86Box, 0 < f263 x)
    (h2 : ∀ x ∈ G101Box, 0 < f263 x) :
    ∀ x ∈ G85Box, 0 < f263 x := by
  intro x hx
  simp only [G85Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((444132549521 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G85Lo, G85Hi, G86Lo, G86Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((444132549521 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G85Lo, G85Hi, G101Lo, G101Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `125` (axis x6): box of `126` ∪ box of `127`. -/
noncomputable def G125Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G125Hi : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000), ((444132549521 : ℝ) / 80000000000)]
def G125Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G125Lo k) (G125Hi k)}

theorem glue125
    (h1 : ∀ x ∈ P61Box, 0 < f263 x)
    (h2 : ∀ x ∈ P62Box, 0 < f263 x) :
    ∀ x ∈ G125Box, 0 < f263 x := by
  intro x hx
  simp only [G125Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G125Lo, G125Hi, P61LoR, P61HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G125Lo, G125Hi, P62LoR, P62HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `128` (axis x6): box of `129` ∪ box of `130`. -/
noncomputable def G128Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((18592852311 : ℝ) / 3200000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G128Hi : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G128Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G128Lo k) (G128Hi k)}

theorem glue128
    (h1 : ∀ x ∈ P63Box, 0 < f263 x)
    (h2 : ∀ x ∈ P64Box, 0 < f263 x) :
    ∀ x ∈ G128Box, 0 < f263 x := by
  intro x hx
  simp only [G128Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G128Lo, G128Hi, P63LoR, P63HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G128Lo, G128Hi, P64LoR, P64HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `124` (axis x5): box of `125` ∪ box of `128`. -/
noncomputable def G124Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G124Hi : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G124Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G124Lo k) (G124Hi k)}

theorem glue124
    (h1 : ∀ x ∈ G125Box, 0 < f263 x)
    (h2 : ∀ x ∈ G128Box, 0 < f263 x) :
    ∀ x ∈ G124Box, 0 < f263 x := by
  intro x hx
  simp only [G124Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G124Lo, G124Hi, G125Lo, G125Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G124Lo, G124Hi, G128Lo, G128Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `134` (axis x4): box of `135` ∪ box of `136`. -/
noncomputable def G134Lo : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), ((423443791267 : ℝ) / 80000000000)]
noncomputable def G134Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((18592852311 : ℝ) / 3200000000), ((444132549521 : ℝ) / 80000000000)]
def G134Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G134Lo k) (G134Hi k)}

theorem glue134
    (h1 : ∀ x ∈ P66Box, 0 < f263 x)
    (h2 : ∀ x ∈ P67Box, 0 < f263 x) :
    ∀ x ∈ G134Box, 0 < f263 x := by
  intro x hx
  simp only [G134Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3721778462203 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G134Lo, G134Hi, P66LoR, P66HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3721778462203 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G134Lo, G134Hi, P67LoR, P67HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `132` (axis x6): box of `133` ∪ box of `134`. -/
noncomputable def G132Lo : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G132Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((18592852311 : ℝ) / 3200000000), ((444132549521 : ℝ) / 80000000000)]
def G132Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G132Lo k) (G132Hi k)}

theorem glue132
    (h1 : ∀ x ∈ P65Box, 0 < f263 x)
    (h2 : ∀ x ∈ G134Box, 0 < f263 x) :
    ∀ x ∈ G132Box, 0 < f263 x := by
  intro x hx
  simp only [G132Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G132Lo, G132Hi, P65LoR, P65HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G132Lo, G132Hi, G134Lo, G134Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `138` (axis x4): box of `139` ∪ box of `140`. -/
noncomputable def G138Lo : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G138Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((423443791267 : ℝ) / 80000000000)]
def G138Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G138Lo k) (G138Hi k)}

theorem glue138
    (h1 : ∀ x ∈ P68Box, 0 < f263 x)
    (h2 : ∀ x ∈ P69Box, 0 < f263 x) :
    ∀ x ∈ G138Box, 0 < f263 x := by
  intro x hx
  simp only [G138Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3721778462203 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G138Lo, G138Hi, P68LoR, P68HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3721778462203 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G138Lo, G138Hi, P69LoR, P69HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `141` (axis x4): box of `142` ∪ box of `143`. -/
noncomputable def G141Lo : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000), ((423443791267 : ℝ) / 80000000000)]
noncomputable def G141Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G141Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G141Lo k) (G141Hi k)}

theorem glue141
    (h1 : ∀ x ∈ P70Box, 0 < f263 x)
    (h2 : ∀ x ∈ P71Box, 0 < f263 x) :
    ∀ x ∈ G141Box, 0 < f263 x := by
  intro x hx
  simp only [G141Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3721778462203 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G141Lo, G141Hi, P70LoR, P70HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3721778462203 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G141Lo, G141Hi, P71LoR, P71HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `137` (axis x6): box of `138` ∪ box of `141`. -/
noncomputable def G137Lo : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G137Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G137Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G137Lo k) (G137Hi k)}

theorem glue137
    (h1 : ∀ x ∈ G138Box, 0 < f263 x)
    (h2 : ∀ x ∈ G141Box, 0 < f263 x) :
    ∀ x ∈ G137Box, 0 < f263 x := by
  intro x hx
  simp only [G137Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G137Lo, G137Hi, G138Lo, G138Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G137Lo, G137Hi, G141Lo, G141Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `131` (axis x5): box of `132` ∪ box of `137`. -/
noncomputable def G131Lo : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G131Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G131Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G131Lo k) (G131Hi k)}

theorem glue131
    (h1 : ∀ x ∈ G132Box, 0 < f263 x)
    (h2 : ∀ x ∈ G137Box, 0 < f263 x) :
    ∀ x ∈ G131Box, 0 < f263 x := by
  intro x hx
  simp only [G131Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G131Lo, G131Hi, G132Lo, G132Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G131Lo, G131Hi, G137Lo, G137Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `123` (axis x4): box of `124` ∪ box of `131`. -/
noncomputable def G123Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G123Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
def G123Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G123Lo k) (G123Hi k)}

theorem glue123
    (h1 : ∀ x ∈ G124Box, 0 < f263 x)
    (h2 : ∀ x ∈ G131Box, 0 < f263 x) :
    ∀ x ∈ G123Box, 0 < f263 x := by
  intro x hx
  simp only [G123Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1779738198087 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G123Lo, G123Hi, G124Lo, G124Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1779738198087 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G123Lo, G123Hi, G131Lo, G131Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `148` (axis x4): box of `149` ∪ box of `150`. -/
noncomputable def G148Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G148Hi : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000), ((485510066029 : ℝ) / 80000000000)]
def G148Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G148Lo k) (G148Hi k)}

theorem glue148
    (h1 : ∀ x ∈ P73Box, 0 < f263 x)
    (h2 : ∀ x ∈ P74Box, 0 < f263 x) :
    ∀ x ∈ G148Box, 0 < f263 x := by
  intro x hx
  simp only [G148Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((679434866029 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G148Lo, G148Hi, P73LoR, P73HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((679434866029 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G148Lo, G148Hi, P74LoR, P74HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `146` (axis x6): box of `147` ∪ box of `148`. -/
noncomputable def G146Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G146Hi : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000), ((485510066029 : ℝ) / 80000000000)]
def G146Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G146Lo k) (G146Hi k)}

theorem glue146
    (h1 : ∀ x ∈ P72Box, 0 < f263 x)
    (h2 : ∀ x ∈ G148Box, 0 < f263 x) :
    ∀ x ∈ G146Box, 0 < f263 x := by
  intro x hx
  simp only [G146Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G146Lo, G146Hi, P72LoR, P72HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G146Lo, G146Hi, G148Lo, G148Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `152` (axis x4): box of `153` ∪ box of `154`. -/
noncomputable def G152Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((18592852311 : ℝ) / 3200000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G152Hi : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000), ((18592852311 : ℝ) / 3200000000)]
def G152Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G152Lo k) (G152Hi k)}

theorem glue152
    (h1 : ∀ x ∈ P75Box, 0 < f263 x)
    (h2 : ∀ x ∈ P76Box, 0 < f263 x) :
    ∀ x ∈ G152Box, 0 < f263 x := by
  intro x hx
  simp only [G152Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((679434866029 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G152Lo, G152Hi, P75LoR, P75HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((679434866029 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G152Lo, G152Hi, P76LoR, P76HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `155` (axis x4): box of `156` ∪ box of `157`. -/
noncomputable def G155Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((18592852311 : ℝ) / 3200000000), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G155Hi : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G155Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G155Lo k) (G155Hi k)}

theorem glue155
    (h1 : ∀ x ∈ P77Box, 0 < f263 x)
    (h2 : ∀ x ∈ P78Box, 0 < f263 x) :
    ∀ x ∈ G155Box, 0 < f263 x := by
  intro x hx
  simp only [G155Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((679434866029 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G155Lo, G155Hi, P77LoR, P77HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((679434866029 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G155Lo, G155Hi, P78LoR, P78HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `151` (axis x6): box of `152` ∪ box of `155`. -/
noncomputable def G151Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((18592852311 : ℝ) / 3200000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G151Hi : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G151Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G151Lo k) (G151Hi k)}

theorem glue151
    (h1 : ∀ x ∈ G152Box, 0 < f263 x)
    (h2 : ∀ x ∈ G155Box, 0 < f263 x) :
    ∀ x ∈ G151Box, 0 < f263 x := by
  intro x hx
  simp only [G151Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G151Lo, G151Hi, G152Lo, G152Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G151Lo, G151Hi, G155Lo, G155Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `145` (axis x5): box of `146` ∪ box of `151`. -/
noncomputable def G145Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G145Hi : Fin 3 → ℝ := ![((1779738198087 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G145Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G145Lo k) (G145Hi k)}

theorem glue145
    (h1 : ∀ x ∈ G146Box, 0 < f263 x)
    (h2 : ∀ x ∈ G151Box, 0 < f263 x) :
    ∀ x ∈ G145Box, 0 < f263 x := by
  intro x hx
  simp only [G145Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G145Lo, G145Hi, G146Lo, G146Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G145Lo, G145Hi, G151Lo, G151Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `144` (axis x4): box of `145` ∪ box of `158`. -/
noncomputable def G144Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G144Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G144Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G144Lo k) (G144Hi k)}

theorem glue144
    (h1 : ∀ x ∈ G145Box, 0 < f263 x)
    (h2 : ∀ x ∈ P79Box, 0 < f263 x) :
    ∀ x ∈ G144Box, 0 < f263 x := by
  intro x hx
  simp only [G144Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1779738198087 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G144Lo, G144Hi, G145Lo, G145Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1779738198087 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G144Lo, G144Hi, P79LoR, P79HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `122` (axis x6): box of `123` ∪ box of `144`. -/
noncomputable def G122Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G122Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G122Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G122Lo k) (G122Hi k)}

theorem glue122
    (h1 : ∀ x ∈ G123Box, 0 < f263 x)
    (h2 : ∀ x ∈ G144Box, 0 < f263 x) :
    ∀ x ∈ G122Box, 0 < f263 x := by
  intro x hx
  simp only [G122Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((444132549521 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G122Lo, G122Hi, G123Lo, G123Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((444132549521 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G122Lo, G122Hi, G144Lo, G144Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `84` (axis x5): box of `85` ∪ box of `122`. -/
noncomputable def G84Lo : Fin 3 → ℝ := ![((808718066029 : ℝ) / 160000000000), ((402755033013 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G84Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G84Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G84Lo k) (G84Hi k)}

theorem glue84
    (h1 : ∀ x ∈ G85Box, 0 < f263 x)
    (h2 : ∀ x ∈ G122Box, 0 < f263 x) :
    ∀ x ∈ G84Box, 0 < f263 x := by
  intro x hx
  simp only [G84Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((444132549521 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G84Lo, G84Hi, G85Lo, G85Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((444132549521 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G84Lo, G84Hi, G122Lo, G122Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `0` (axis x4): box of `1` ∪ box of `84`. -/
noncomputable def G0Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G0Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000)]
def G0Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G0Lo k) (G0Hi k)}

theorem glue0
    (h1 : ∀ x ∈ G1Box, 0 < f263 x)
    (h2 : ∀ x ∈ G84Box, 0 < f263 x) :
    ∀ x ∈ G0Box, 0 < f263 x := by
  intro x hx
  simp only [G0Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((808718066029 : ℝ) / 160000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G0Lo, G0Hi, G1Lo, G1Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((808718066029 : ℝ) / 160000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G0Lo, G0Hi, G84Lo, G84Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- **The whole cell0 tree**: `0 < f263` on the cell0 root box (80 pass
leaves + 79 glue, applied bottom-up).  Unconditional: pass 79 is closed by the
three-branch `dMatan`/`dMatanOK` (lane `wt0-matan-neg-w1`). -/
theorem cell0_root : ∀ x ∈ G0Box, 0 < f263 x :=
  glue0 (glue1 (glue2 (glue3 (glue4 (glue5 (glue6 (glue7 (P0leaf) (P1leaf)) (glue10 (P2leaf) (P3leaf))) (glue13 (P4leaf) (P5leaf))) (glue16 (P6leaf) (P7leaf))) (glue19 (glue20 (P8leaf) (P9leaf)) (glue23 (P10leaf) (P11leaf)))) (glue26 (glue27 (glue28 (glue29 (P12leaf) (P13leaf)) (glue32 (P14leaf) (P15leaf))) (glue35 (P16leaf) (P17leaf))) (glue38 (glue39 (P18leaf) (P19leaf)) (glue42 (P20leaf) (P21leaf))))) (glue45 (glue46 (glue47 (glue48 (glue49 (P22leaf) (P23leaf)) (P24leaf)) (glue53 (glue54 (P25leaf) (P26leaf)) (glue57 (P27leaf) (P28leaf)))) (glue60 (glue61 (P29leaf) (P30leaf)) (glue64 (P31leaf) (P32leaf)))) (glue67 (glue68 (glue69 (P33leaf) (P34leaf)) (glue72 (P35leaf) (P36leaf))) (glue75 (glue76 (P37leaf) (P38leaf)) (glue79 (P39leaf) (glue81 (P40leaf) (P41leaf))))))) (glue84 (glue85 (glue86 (glue87 (glue88 (P42leaf) (P43leaf)) (glue91 (P44leaf) (P45leaf))) (glue94 (glue95 (P46leaf) (P47leaf)) (glue98 (P48leaf) (P49leaf)))) (glue101 (glue102 (glue103 (P50leaf) (P51leaf)) (glue106 (P52leaf) (P53leaf))) (glue109 (glue110 (P54leaf) (glue112 (P55leaf) (P56leaf))) (glue115 (glue116 (P57leaf) (P58leaf)) (glue119 (P59leaf) (P60leaf)))))) (glue122 (glue123 (glue124 (glue125 (P61leaf) (P62leaf)) (glue128 (P63leaf) (P64leaf))) (glue131 (glue132 (P65leaf) (glue134 (P66leaf) (P67leaf))) (glue137 (glue138 (P68leaf) (P69leaf)) (glue141 (P70leaf) (P71leaf))))) (glue144 (glue145 (glue146 (P72leaf) (glue148 (P73leaf) (P74leaf))) (glue151 (glue152 (P75leaf) (P76leaf)) (glue155 (P77leaf) (P78leaf)))) (P79leaf))))

#print axioms cell0_root

/-- **The cell0 tree in the bank's `hcell0` shape** (the same literals):
the discharge of the bank reduction's `hcell0` hypothesis, unconditional. -/
theorem cell0_hcell0 : ∀ x : Fin 3 → ℝ,
    x 0 ∈ Set.Icc ((40401 : ℝ) / 10000) ((485510066029 : ℝ) / 80000000000) ∧
    x 1 ∈ Set.Icc ((402755033013 : ℝ) / 80000000000) ((485510066029 : ℝ) / 80000000000) ∧
    x 2 ∈ Set.Icc ((402755033013 : ℝ) / 80000000000) ((485510066029 : ℝ) / 80000000000) →
    0 < f263 x := by
  intro x hx
  refine cell0_root x ?_
  intro k
  fin_cases k
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2

#print axioms cell0_hcell0


end Wt0Cell80
end Kepler.Text.TaylorSecond
