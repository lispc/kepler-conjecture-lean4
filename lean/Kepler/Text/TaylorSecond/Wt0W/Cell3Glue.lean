/-
wt0 sibling-cell glue (prep-QZECFIC wt0,3) — lane `wt0-cells7-r1-w1`.

Each glue node is one 1-D split of the reconstructed bisection tree: the
parent box is the union of the two children boxes, so the parent's
`f263`-positivity follows from the children's.  No arithmetic.
-/
import Kepler.Text.TaylorSecond.Wt0W.Cell3Passes1
import Kepler.Text.TaylorSecond.Wt0W.Cell3Passes2
import Kepler.Text.TaylorSecond.Wt0W.Cell3Passes3

namespace Kepler.Text.TaylorSecond
namespace Wt0Sib.C3

open Kepler.Text
open HOL2
open Wt0Jet
open NLI2
open Wt0GI
open Wt0GILeaf
open Wt0Cell

set_option autoImplicit false


/-- glue `6` (axis x4): box of `7` ∪ box of `8`. -/
noncomputable def G6Lo : Fin 3 → ℝ := ![((757106009031 : ℝ) / 160000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G6Hi : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000), ((423443791267 : ℝ) / 80000000000)]
def G6Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G6Lo k) (G6Hi k)}

theorem glue6
    (h1 : ∀ x ∈ P0Box, 0 < f263 x)
    (h2 : ∀ x ∈ P1Box, 0 < f263 x) :
    ∀ x ∈ G6Box, 0 < f263 x := by
  intro x hx
  simp only [G6Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1567690548819 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G6Lo, G6Hi, P0LoR, P0HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1567690548819 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G6Lo, G6Hi, P1LoR, P1HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `5` (axis x5): box of `6` ∪ box of `9`. -/
noncomputable def G5Lo : Fin 3 → ℝ := ![((757106009031 : ℝ) / 160000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G5Hi : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000)]
def G5Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G5Lo k) (G5Hi k)}

theorem glue5
    (h1 : ∀ x ∈ G6Box, 0 < f263 x)
    (h2 : ∀ x ∈ P2Box, 0 < f263 x) :
    ∀ x ∈ G5Box, 0 < f263 x := by
  intro x hx
  simp only [G5Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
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
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G5Lo, G5Hi, P2LoR, P2HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `10` (axis x5): box of `11` ∪ box of `12`. -/
noncomputable def G10Lo : Fin 3 → ℝ := ![((757106009031 : ℝ) / 160000000000), (4 : ℝ), ((423443791267 : ℝ) / 80000000000)]
noncomputable def G10Hi : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
def G10Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G10Lo k) (G10Hi k)}

theorem glue10
    (h1 : ∀ x ∈ P3Box, 0 < f263 x)
    (h2 : ∀ x ∈ P4Box, 0 < f263 x) :
    ∀ x ∈ G10Box, 0 < f263 x := by
  intro x hx
  simp only [G10Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G10Lo, G10Hi, P3LoR, P3HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G10Lo, G10Hi, P4LoR, P4HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `4` (axis x6): box of `5` ∪ box of `10`. -/
noncomputable def G4Lo : Fin 3 → ℝ := ![((757106009031 : ℝ) / 160000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G4Hi : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
def G4Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G4Lo k) (G4Hi k)}

theorem glue4
    (h1 : ∀ x ∈ G5Box, 0 < f263 x)
    (h2 : ∀ x ∈ G10Box, 0 < f263 x) :
    ∀ x ∈ G4Box, 0 < f263 x := by
  intro x hx
  simp only [G4Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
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
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G4Lo, G4Hi, G10Lo, G10Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `14` (axis x5): box of `15` ∪ box of `16`. -/
noncomputable def G14Lo : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G14Hi : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), ((2891020132059 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000)]
def G14Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G14Lo k) (G14Hi k)}

theorem glue14
    (h1 : ∀ x ∈ P5Box, 0 < f263 x)
    (h2 : ∀ x ∈ P6Box, 0 < f263 x) :
    ∀ x ∈ G14Box, 0 < f263 x := by
  intro x hx
  simp only [G14Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G14Lo, G14Hi, P5LoR, P5HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G14Lo, G14Hi, P6LoR, P6HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `17` (axis x5): box of `18` ∪ box of `19`. -/
noncomputable def G17Lo : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), (4 : ℝ), ((423443791267 : ℝ) / 80000000000)]
noncomputable def G17Hi : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
def G17Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G17Lo k) (G17Hi k)}

theorem glue17
    (h1 : ∀ x ∈ P7Box, 0 < f263 x)
    (h2 : ∀ x ∈ P8Box, 0 < f263 x) :
    ∀ x ∈ G17Box, 0 < f263 x := by
  intro x hx
  simp only [G17Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G17Lo, G17Hi, P7LoR, P7HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G17Lo, G17Hi, P8LoR, P8HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `13` (axis x6): box of `14` ∪ box of `17`. -/
noncomputable def G13Lo : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G13Hi : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
def G13Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G13Lo k) (G13Hi k)}

theorem glue13
    (h1 : ∀ x ∈ G14Box, 0 < f263 x)
    (h2 : ∀ x ∈ G17Box, 0 < f263 x) :
    ∀ x ∈ G13Box, 0 < f263 x := by
  intro x hx
  simp only [G13Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G13Lo, G13Hi, G14Lo, G14Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G13Lo, G13Hi, G17Lo, G17Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `3` (axis x4): box of `4` ∪ box of `13`. -/
noncomputable def G3Lo : Fin 3 → ℝ := ![((757106009031 : ℝ) / 160000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G3Hi : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
def G3Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G3Lo k) (G3Hi k)}

theorem glue3
    (h1 : ∀ x ∈ G4Box, 0 < f263 x)
    (h2 : ∀ x ∈ G13Box, 0 < f263 x) :
    ∀ x ∈ G3Box, 0 < f263 x := by
  intro x hx
  simp only [G3Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3242338159151 : ℝ) / 640000000000)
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
    have hc' : ((3242338159151 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G3Lo, G3Hi, G13Lo, G13Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `22` (axis x5): box of `23` ∪ box of `24`. -/
noncomputable def G22Lo : Fin 3 → ℝ := ![((757106009031 : ℝ) / 160000000000), ((2891020132059 : ℝ) / 640000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G22Hi : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000)]
def G22Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G22Lo k) (G22Hi k)}

theorem glue22
    (h1 : ∀ x ∈ P9Box, 0 < f263 x)
    (h2 : ∀ x ∈ P10Box, 0 < f263 x) :
    ∀ x ∈ G22Box, 0 < f263 x := by
  intro x hx
  simp only [G22Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G22Lo, G22Hi, P9LoR, P9HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G22Lo, G22Hi, P10LoR, P10HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `25` (axis x5): box of `26` ∪ box of `27`. -/
noncomputable def G25Lo : Fin 3 → ℝ := ![((757106009031 : ℝ) / 160000000000), ((2891020132059 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000)]
noncomputable def G25Hi : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000)]
def G25Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G25Lo k) (G25Hi k)}

theorem glue25
    (h1 : ∀ x ∈ P11Box, 0 < f263 x)
    (h2 : ∀ x ∈ P12Box, 0 < f263 x) :
    ∀ x ∈ G25Box, 0 < f263 x := by
  intro x hx
  simp only [G25Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G25Lo, G25Hi, P11LoR, P11HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G25Lo, G25Hi, P12LoR, P12HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `21` (axis x6): box of `22` ∪ box of `25`. -/
noncomputable def G21Lo : Fin 3 → ℝ := ![((757106009031 : ℝ) / 160000000000), ((2891020132059 : ℝ) / 640000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G21Hi : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000)]
def G21Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G21Lo k) (G21Hi k)}

theorem glue21
    (h1 : ∀ x ∈ G22Box, 0 < f263 x)
    (h2 : ∀ x ∈ G25Box, 0 < f263 x) :
    ∀ x ∈ G21Box, 0 < f263 x := by
  intro x hx
  simp only [G21Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G21Lo, G21Hi, G22Lo, G22Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G21Lo, G21Hi, G25Lo, G25Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `28` (axis x6): box of `29` ∪ box of `30`. -/
noncomputable def G28Lo : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G28Hi : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000)]
def G28Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G28Lo k) (G28Hi k)}

theorem glue28
    (h1 : ∀ x ∈ P13Box, 0 < f263 x)
    (h2 : ∀ x ∈ P14Box, 0 < f263 x) :
    ∀ x ∈ G28Box, 0 < f263 x := by
  intro x hx
  simp only [G28Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G28Lo, G28Hi, P13LoR, P13HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G28Lo, G28Hi, P14LoR, P14HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `20` (axis x4): box of `21` ∪ box of `28`. -/
noncomputable def G20Lo : Fin 3 → ℝ := ![((757106009031 : ℝ) / 160000000000), ((2891020132059 : ℝ) / 640000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G20Hi : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000)]
def G20Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G20Lo k) (G20Hi k)}

theorem glue20
    (h1 : ∀ x ∈ G21Box, 0 < f263 x)
    (h2 : ∀ x ∈ G28Box, 0 < f263 x) :
    ∀ x ∈ G20Box, 0 < f263 x := by
  intro x hx
  simp only [G20Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3242338159151 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G20Lo, G20Hi, G21Lo, G21Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3242338159151 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G20Lo, G20Hi, G28Lo, G28Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `2` (axis x5): box of `3` ∪ box of `20`. -/
noncomputable def G2Lo : Fin 3 → ℝ := ![((757106009031 : ℝ) / 160000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G2Hi : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000)]
def G2Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G2Lo k) (G2Hi k)}

theorem glue2
    (h1 : ∀ x ∈ G3Box, 0 < f263 x)
    (h2 : ∀ x ∈ G20Box, 0 < f263 x) :
    ∀ x ∈ G2Box, 0 < f263 x := by
  intro x hx
  simp only [G2Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G2Lo, G2Hi, G20Lo, G20Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `34` (axis x5): box of `35` ∪ box of `36`. -/
noncomputable def G34Lo : Fin 3 → ℝ := ![((757106009031 : ℝ) / 160000000000), (4 : ℝ), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G34Hi : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000)]
def G34Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G34Lo k) (G34Hi k)}

theorem glue34
    (h1 : ∀ x ∈ P15Box, 0 < f263 x)
    (h2 : ∀ x ∈ P16Box, 0 < f263 x) :
    ∀ x ∈ G34Box, 0 < f263 x := by
  intro x hx
  simp only [G34Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G34Lo, G34Hi, P15LoR, P15HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G34Lo, G34Hi, P16LoR, P16HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `37` (axis x5): box of `38` ∪ box of `39`. -/
noncomputable def G37Lo : Fin 3 → ℝ := ![((757106009031 : ℝ) / 160000000000), (4 : ℝ), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G37Hi : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000)]
def G37Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G37Lo k) (G37Hi k)}

theorem glue37
    (h1 : ∀ x ∈ P17Box, 0 < f263 x)
    (h2 : ∀ x ∈ P18Box, 0 < f263 x) :
    ∀ x ∈ G37Box, 0 < f263 x := by
  intro x hx
  simp only [G37Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G37Lo, G37Hi, P17LoR, P17HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G37Lo, G37Hi, P18LoR, P18HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `33` (axis x6): box of `34` ∪ box of `37`. -/
noncomputable def G33Lo : Fin 3 → ℝ := ![((757106009031 : ℝ) / 160000000000), (4 : ℝ), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G33Hi : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000)]
def G33Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G33Lo k) (G33Hi k)}

theorem glue33
    (h1 : ∀ x ∈ G34Box, 0 < f263 x)
    (h2 : ∀ x ∈ G37Box, 0 < f263 x) :
    ∀ x ∈ G33Box, 0 < f263 x := by
  intro x hx
  simp only [G33Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G33Lo, G33Hi, G34Lo, G34Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G33Lo, G33Hi, G37Lo, G37Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `41` (axis x5): box of `42` ∪ box of `43`. -/
noncomputable def G41Lo : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), (4 : ℝ), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G41Hi : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), ((2891020132059 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000)]
def G41Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G41Lo k) (G41Hi k)}

theorem glue41
    (h1 : ∀ x ∈ P19Box, 0 < f263 x)
    (h2 : ∀ x ∈ P20Box, 0 < f263 x) :
    ∀ x ∈ G41Box, 0 < f263 x := by
  intro x hx
  simp only [G41Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G41Lo, G41Hi, P19LoR, P19HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G41Lo, G41Hi, P20LoR, P20HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `44` (axis x5): box of `45` ∪ box of `46`. -/
noncomputable def G44Lo : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), (4 : ℝ), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G44Hi : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), ((2891020132059 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000)]
def G44Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G44Lo k) (G44Hi k)}

theorem glue44
    (h1 : ∀ x ∈ P21Box, 0 < f263 x)
    (h2 : ∀ x ∈ P22Box, 0 < f263 x) :
    ∀ x ∈ G44Box, 0 < f263 x := by
  intro x hx
  simp only [G44Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G44Lo, G44Hi, P21LoR, P21HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G44Lo, G44Hi, P22LoR, P22HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `40` (axis x6): box of `41` ∪ box of `44`. -/
noncomputable def G40Lo : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), (4 : ℝ), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G40Hi : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), ((2891020132059 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000)]
def G40Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G40Lo k) (G40Hi k)}

theorem glue40
    (h1 : ∀ x ∈ G41Box, 0 < f263 x)
    (h2 : ∀ x ∈ G44Box, 0 < f263 x) :
    ∀ x ∈ G40Box, 0 < f263 x := by
  intro x hx
  simp only [G40Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G40Lo, G40Hi, G41Lo, G41Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G40Lo, G40Hi, G44Lo, G44Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `32` (axis x4): box of `33` ∪ box of `40`. -/
noncomputable def G32Lo : Fin 3 → ℝ := ![((757106009031 : ℝ) / 160000000000), (4 : ℝ), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G32Hi : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), ((2891020132059 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000)]
def G32Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G32Lo k) (G32Hi k)}

theorem glue32
    (h1 : ∀ x ∈ G33Box, 0 < f263 x)
    (h2 : ∀ x ∈ G40Box, 0 < f263 x) :
    ∀ x ∈ G32Box, 0 < f263 x := by
  intro x hx
  simp only [G32Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3242338159151 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G32Lo, G32Hi, G33Lo, G33Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3242338159151 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G32Lo, G32Hi, G40Lo, G40Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `49` (axis x5): box of `50` ∪ box of `51`. -/
noncomputable def G49Lo : Fin 3 → ℝ := ![((757106009031 : ℝ) / 160000000000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G49Hi : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000)]
def G49Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G49Lo k) (G49Hi k)}

theorem glue49
    (h1 : ∀ x ∈ P23Box, 0 < f263 x)
    (h2 : ∀ x ∈ P24Box, 0 < f263 x) :
    ∀ x ∈ G49Box, 0 < f263 x := by
  intro x hx
  simp only [G49Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G49Lo, G49Hi, P23LoR, P23HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G49Lo, G49Hi, P24LoR, P24HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `52` (axis x5): box of `53` ∪ box of `54`. -/
noncomputable def G52Lo : Fin 3 → ℝ := ![((757106009031 : ℝ) / 160000000000), ((2891020132059 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G52Hi : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G52Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G52Lo k) (G52Hi k)}

theorem glue52
    (h1 : ∀ x ∈ P25Box, 0 < f263 x)
    (h2 : ∀ x ∈ P26Box, 0 < f263 x) :
    ∀ x ∈ G52Box, 0 < f263 x := by
  intro x hx
  simp only [G52Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G52Lo, G52Hi, P25LoR, P25HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G52Lo, G52Hi, P26LoR, P26HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `48` (axis x6): box of `49` ∪ box of `52`. -/
noncomputable def G48Lo : Fin 3 → ℝ := ![((757106009031 : ℝ) / 160000000000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G48Hi : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G48Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G48Lo k) (G48Hi k)}

theorem glue48
    (h1 : ∀ x ∈ G49Box, 0 < f263 x)
    (h2 : ∀ x ∈ G52Box, 0 < f263 x) :
    ∀ x ∈ G48Box, 0 < f263 x := by
  intro x hx
  simp only [G48Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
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
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G48Lo, G48Hi, G52Lo, G52Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `57` (axis x5): box of `58` ∪ box of `59`. -/
noncomputable def G57Lo : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G57Hi : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G57Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G57Lo k) (G57Hi k)}

theorem glue57
    (h1 : ∀ x ∈ P28Box, 0 < f263 x)
    (h2 : ∀ x ∈ P29Box, 0 < f263 x) :
    ∀ x ∈ G57Box, 0 < f263 x := by
  intro x hx
  simp only [G57Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G57Lo, G57Hi, P28LoR, P28HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G57Lo, G57Hi, P29LoR, P29HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `55` (axis x6): box of `56` ∪ box of `57`. -/
noncomputable def G55Lo : Fin 3 → ℝ := ![((3242338159151 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G55Hi : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G55Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G55Lo k) (G55Hi k)}

theorem glue55
    (h1 : ∀ x ∈ P27Box, 0 < f263 x)
    (h2 : ∀ x ∈ G57Box, 0 < f263 x) :
    ∀ x ∈ G55Box, 0 < f263 x := by
  intro x hx
  simp only [G55Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G55Lo, G55Hi, P27LoR, P27HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G55Lo, G55Hi, G57Lo, G57Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `47` (axis x4): box of `48` ∪ box of `55`. -/
noncomputable def G47Lo : Fin 3 → ℝ := ![((757106009031 : ℝ) / 160000000000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G47Hi : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G47Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G47Lo k) (G47Hi k)}

theorem glue47
    (h1 : ∀ x ∈ G48Box, 0 < f263 x)
    (h2 : ∀ x ∈ G55Box, 0 < f263 x) :
    ∀ x ∈ G47Box, 0 < f263 x := by
  intro x hx
  simp only [G47Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3242338159151 : ℝ) / 640000000000)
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
    have hc' : ((3242338159151 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G47Lo, G47Hi, G55Lo, G55Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `31` (axis x5): box of `32` ∪ box of `47`. -/
noncomputable def G31Lo : Fin 3 → ℝ := ![((757106009031 : ℝ) / 160000000000), (4 : ℝ), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G31Hi : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G31Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G31Lo k) (G31Hi k)}

theorem glue31
    (h1 : ∀ x ∈ G32Box, 0 < f263 x)
    (h2 : ∀ x ∈ G47Box, 0 < f263 x) :
    ∀ x ∈ G31Box, 0 < f263 x := by
  intro x hx
  simp only [G31Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G31Lo, G31Hi, G32Lo, G32Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G31Lo, G31Hi, G47Lo, G47Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `1` (axis x6): box of `2` ∪ box of `31`. -/
noncomputable def G1Lo : Fin 3 → ℝ := ![((757106009031 : ℝ) / 160000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G1Hi : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G1Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G1Lo k) (G1Hi k)}

theorem glue1
    (h1 : ∀ x ∈ G2Box, 0 < f263 x)
    (h2 : ∀ x ∈ G31Box, 0 < f263 x) :
    ∀ x ∈ G1Box, 0 < f263 x := by
  intro x hx
  simp only [G1Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((444132549521 : ℝ) / 80000000000)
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
    have hc' : ((444132549521 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G1Lo, G1Hi, G31Lo, G31Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `64` (axis x5): box of `65` ∪ box of `66`. -/
noncomputable def G64Lo : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G64Hi : Fin 3 → ℝ := ![((734033281041 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000)]
def G64Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G64Lo k) (G64Hi k)}

theorem glue64
    (h1 : ∀ x ∈ P30Box, 0 < f263 x)
    (h2 : ∀ x ∈ P31Box, 0 < f263 x) :
    ∀ x ∈ G64Box, 0 < f263 x := by
  intro x hx
  simp only [G64Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G64Lo, G64Hi, P30LoR, P30HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G64Lo, G64Hi, P31LoR, P31HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `67` (axis x5): box of `68` ∪ box of `69`. -/
noncomputable def G67Lo : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), (4 : ℝ), ((423443791267 : ℝ) / 80000000000)]
noncomputable def G67Hi : Fin 3 → ℝ := ![((734033281041 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
def G67Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G67Lo k) (G67Hi k)}

theorem glue67
    (h1 : ∀ x ∈ P32Box, 0 < f263 x)
    (h2 : ∀ x ∈ P33Box, 0 < f263 x) :
    ∀ x ∈ G67Box, 0 < f263 x := by
  intro x hx
  simp only [G67Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G67Lo, G67Hi, P32LoR, P32HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G67Lo, G67Hi, P33LoR, P33HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `63` (axis x6): box of `64` ∪ box of `67`. -/
noncomputable def G63Lo : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G63Hi : Fin 3 → ℝ := ![((734033281041 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
def G63Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G63Lo k) (G63Hi k)}

theorem glue63
    (h1 : ∀ x ∈ G64Box, 0 < f263 x)
    (h2 : ∀ x ∈ G67Box, 0 < f263 x) :
    ∀ x ∈ G63Box, 0 < f263 x := by
  intro x hx
  simp only [G63Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G63Lo, G63Hi, G64Lo, G64Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G63Lo, G63Hi, G67Lo, G67Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `71` (axis x5): box of `72` ∪ box of `73`. -/
noncomputable def G71Lo : Fin 3 → ℝ := ![((734033281041 : ℝ) / 128000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G71Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000)]
def G71Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G71Lo k) (G71Hi k)}

theorem glue71
    (h1 : ∀ x ∈ P34Box, 0 < f263 x)
    (h2 : ∀ x ∈ P35Box, 0 < f263 x) :
    ∀ x ∈ G71Box, 0 < f263 x := by
  intro x hx
  simp only [G71Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G71Lo, G71Hi, P34LoR, P34HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G71Lo, G71Hi, P35LoR, P35HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `74` (axis x5): box of `75` ∪ box of `76`. -/
noncomputable def G74Lo : Fin 3 → ℝ := ![((734033281041 : ℝ) / 128000000000), (4 : ℝ), ((423443791267 : ℝ) / 80000000000)]
noncomputable def G74Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
def G74Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G74Lo k) (G74Hi k)}

theorem glue74
    (h1 : ∀ x ∈ P36Box, 0 < f263 x)
    (h2 : ∀ x ∈ P37Box, 0 < f263 x) :
    ∀ x ∈ G74Box, 0 < f263 x := by
  intro x hx
  simp only [G74Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G74Lo, G74Hi, P36LoR, P36HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G74Lo, G74Hi, P37LoR, P37HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `70` (axis x6): box of `71` ∪ box of `74`. -/
noncomputable def G70Lo : Fin 3 → ℝ := ![((734033281041 : ℝ) / 128000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G70Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
def G70Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G70Lo k) (G70Hi k)}

theorem glue70
    (h1 : ∀ x ∈ G71Box, 0 < f263 x)
    (h2 : ∀ x ∈ G74Box, 0 < f263 x) :
    ∀ x ∈ G70Box, 0 < f263 x := by
  intro x hx
  simp only [G70Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G70Lo, G70Hi, G71Lo, G71Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G70Lo, G70Hi, G74Lo, G74Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `62` (axis x4): box of `63` ∪ box of `70`. -/
noncomputable def G62Lo : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G62Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
def G62Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G62Lo k) (G62Hi k)}

theorem glue62
    (h1 : ∀ x ∈ G63Box, 0 < f263 x)
    (h2 : ∀ x ∈ G70Box, 0 < f263 x) :
    ∀ x ∈ G62Box, 0 < f263 x := by
  intro x hx
  simp only [G62Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((734033281041 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G62Lo, G62Hi, G63Lo, G63Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((734033281041 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G62Lo, G62Hi, G70Lo, G70Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `78` (axis x6): box of `79` ∪ box of `80`. -/
noncomputable def G78Lo : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), ((2891020132059 : ℝ) / 640000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G78Hi : Fin 3 → ℝ := ![((734033281041 : ℝ) / 128000000000), ((1611020132059 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000)]
def G78Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G78Lo k) (G78Hi k)}

theorem glue78
    (h1 : ∀ x ∈ P38Box, 0 < f263 x)
    (h2 : ∀ x ∈ P39Box, 0 < f263 x) :
    ∀ x ∈ G78Box, 0 < f263 x := by
  intro x hx
  simp only [G78Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G78Lo, G78Hi, P38LoR, P38HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G78Lo, G78Hi, P39LoR, P39HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `82` (axis x5): box of `83` ∪ box of `84`. -/
noncomputable def G82Lo : Fin 3 → ℝ := ![((734033281041 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G82Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000)]
def G82Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G82Lo k) (G82Hi k)}

theorem glue82
    (h1 : ∀ x ∈ P40Box, 0 < f263 x)
    (h2 : ∀ x ∈ P41Box, 0 < f263 x) :
    ∀ x ∈ G82Box, 0 < f263 x := by
  intro x hx
  simp only [G82Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G82Lo, G82Hi, P40LoR, P40HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G82Lo, G82Hi, P41LoR, P41HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `85` (axis x5): box of `86` ∪ box of `87`. -/
noncomputable def G85Lo : Fin 3 → ℝ := ![((734033281041 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000)]
noncomputable def G85Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000)]
def G85Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G85Lo k) (G85Hi k)}

theorem glue85
    (h1 : ∀ x ∈ P42Box, 0 < f263 x)
    (h2 : ∀ x ∈ P43Box, 0 < f263 x) :
    ∀ x ∈ G85Box, 0 < f263 x := by
  intro x hx
  simp only [G85Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G85Lo, G85Hi, P42LoR, P42HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G85Lo, G85Hi, P43LoR, P43HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `81` (axis x6): box of `82` ∪ box of `85`. -/
noncomputable def G81Lo : Fin 3 → ℝ := ![((734033281041 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G81Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000)]
def G81Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G81Lo k) (G81Hi k)}

theorem glue81
    (h1 : ∀ x ∈ G82Box, 0 < f263 x)
    (h2 : ∀ x ∈ G85Box, 0 < f263 x) :
    ∀ x ∈ G81Box, 0 < f263 x := by
  intro x hx
  simp only [G81Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G81Lo, G81Hi, G82Lo, G82Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G81Lo, G81Hi, G85Lo, G85Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `77` (axis x4): box of `78` ∪ box of `81`. -/
noncomputable def G77Lo : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), ((2891020132059 : ℝ) / 640000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G77Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000)]
def G77Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G77Lo k) (G77Hi k)}

theorem glue77
    (h1 : ∀ x ∈ G78Box, 0 < f263 x)
    (h2 : ∀ x ∈ G81Box, 0 < f263 x) :
    ∀ x ∈ G77Box, 0 < f263 x := by
  intro x hx
  simp only [G77Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((734033281041 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G77Lo, G77Hi, G78Lo, G78Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((734033281041 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G77Lo, G77Hi, G81Lo, G81Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `61` (axis x5): box of `62` ∪ box of `77`. -/
noncomputable def G61Lo : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G61Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000)]
def G61Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G61Lo k) (G61Hi k)}

theorem glue61
    (h1 : ∀ x ∈ G62Box, 0 < f263 x)
    (h2 : ∀ x ∈ G77Box, 0 < f263 x) :
    ∀ x ∈ G61Box, 0 < f263 x := by
  intro x hx
  simp only [G61Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G61Lo, G61Hi, G62Lo, G62Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G61Lo, G61Hi, G77Lo, G77Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `91` (axis x5): box of `92` ∪ box of `93`. -/
noncomputable def G91Lo : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), (4 : ℝ), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G91Hi : Fin 3 → ℝ := ![((734033281041 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000)]
def G91Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G91Lo k) (G91Hi k)}

theorem glue91
    (h1 : ∀ x ∈ P44Box, 0 < f263 x)
    (h2 : ∀ x ∈ P45Box, 0 < f263 x) :
    ∀ x ∈ G91Box, 0 < f263 x := by
  intro x hx
  simp only [G91Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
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
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G91Lo, G91Hi, P45LoR, P45HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `94` (axis x5): box of `95` ∪ box of `96`. -/
noncomputable def G94Lo : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), (4 : ℝ), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G94Hi : Fin 3 → ℝ := ![((734033281041 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000)]
def G94Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G94Lo k) (G94Hi k)}

theorem glue94
    (h1 : ∀ x ∈ P46Box, 0 < f263 x)
    (h2 : ∀ x ∈ P47Box, 0 < f263 x) :
    ∀ x ∈ G94Box, 0 < f263 x := by
  intro x hx
  simp only [G94Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G94Lo, G94Hi, P46LoR, P46HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G94Lo, G94Hi, P47LoR, P47HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `90` (axis x6): box of `91` ∪ box of `94`. -/
noncomputable def G90Lo : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), (4 : ℝ), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G90Hi : Fin 3 → ℝ := ![((734033281041 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000)]
def G90Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G90Lo k) (G90Hi k)}

theorem glue90
    (h1 : ∀ x ∈ G91Box, 0 < f263 x)
    (h2 : ∀ x ∈ G94Box, 0 < f263 x) :
    ∀ x ∈ G90Box, 0 < f263 x := by
  intro x hx
  simp only [G90Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G90Lo, G90Hi, G91Lo, G91Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G90Lo, G90Hi, G94Lo, G94Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `98` (axis x5): box of `99` ∪ box of `100`. -/
noncomputable def G98Lo : Fin 3 → ℝ := ![((734033281041 : ℝ) / 128000000000), (4 : ℝ), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G98Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000)]
def G98Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G98Lo k) (G98Hi k)}

theorem glue98
    (h1 : ∀ x ∈ P48Box, 0 < f263 x)
    (h2 : ∀ x ∈ P49Box, 0 < f263 x) :
    ∀ x ∈ G98Box, 0 < f263 x := by
  intro x hx
  simp only [G98Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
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
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G98Lo, G98Hi, P49LoR, P49HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `101` (axis x5): box of `102` ∪ box of `103`. -/
noncomputable def G101Lo : Fin 3 → ℝ := ![((734033281041 : ℝ) / 128000000000), (4 : ℝ), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G101Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000)]
def G101Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G101Lo k) (G101Hi k)}

theorem glue101
    (h1 : ∀ x ∈ P50Box, 0 < f263 x)
    (h2 : ∀ x ∈ P51Box, 0 < f263 x) :
    ∀ x ∈ G101Box, 0 < f263 x := by
  intro x hx
  simp only [G101Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G101Lo, G101Hi, P50LoR, P50HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G101Lo, G101Hi, P51LoR, P51HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `97` (axis x6): box of `98` ∪ box of `101`. -/
noncomputable def G97Lo : Fin 3 → ℝ := ![((734033281041 : ℝ) / 128000000000), (4 : ℝ), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G97Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000)]
def G97Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G97Lo k) (G97Hi k)}

theorem glue97
    (h1 : ∀ x ∈ G98Box, 0 < f263 x)
    (h2 : ∀ x ∈ G101Box, 0 < f263 x) :
    ∀ x ∈ G97Box, 0 < f263 x := by
  intro x hx
  simp only [G97Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G97Lo, G97Hi, G98Lo, G98Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G97Lo, G97Hi, G101Lo, G101Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `89` (axis x4): box of `90` ∪ box of `97`. -/
noncomputable def G89Lo : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), (4 : ℝ), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G89Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000)]
def G89Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G89Lo k) (G89Hi k)}

theorem glue89
    (h1 : ∀ x ∈ G90Box, 0 < f263 x)
    (h2 : ∀ x ∈ G97Box, 0 < f263 x) :
    ∀ x ∈ G89Box, 0 < f263 x := by
  intro x hx
  simp only [G89Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((734033281041 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G89Lo, G89Hi, G90Lo, G90Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((734033281041 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G89Lo, G89Hi, G97Lo, G97Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `107` (axis x5): box of `108` ∪ box of `109`. -/
noncomputable def G107Lo : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), ((2891020132059 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G107Hi : Fin 3 → ℝ := ![((734033281041 : ℝ) / 128000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G107Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G107Lo k) (G107Hi k)}

theorem glue107
    (h1 : ∀ x ∈ P53Box, 0 < f263 x)
    (h2 : ∀ x ∈ P54Box, 0 < f263 x) :
    ∀ x ∈ G107Box, 0 < f263 x := by
  intro x hx
  simp only [G107Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G107Lo, G107Hi, P53LoR, P53HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G107Lo, G107Hi, P54LoR, P54HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `105` (axis x6): box of `106` ∪ box of `107`. -/
noncomputable def G105Lo : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G105Hi : Fin 3 → ℝ := ![((734033281041 : ℝ) / 128000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G105Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G105Lo k) (G105Hi k)}

theorem glue105
    (h1 : ∀ x ∈ P52Box, 0 < f263 x)
    (h2 : ∀ x ∈ G107Box, 0 < f263 x) :
    ∀ x ∈ G105Box, 0 < f263 x := by
  intro x hx
  simp only [G105Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G105Lo, G105Hi, P52LoR, P52HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G105Lo, G105Hi, G107Lo, G107Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `111` (axis x5): box of `112` ∪ box of `113`. -/
noncomputable def G111Lo : Fin 3 → ℝ := ![((734033281041 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G111Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000)]
def G111Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G111Lo k) (G111Hi k)}

theorem glue111
    (h1 : ∀ x ∈ P55Box, 0 < f263 x)
    (h2 : ∀ x ∈ P56Box, 0 < f263 x) :
    ∀ x ∈ G111Box, 0 < f263 x := by
  intro x hx
  simp only [G111Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G111Lo, G111Hi, P55LoR, P55HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G111Lo, G111Hi, P56LoR, P56HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `114` (axis x5): box of `115` ∪ box of `116`. -/
noncomputable def G114Lo : Fin 3 → ℝ := ![((734033281041 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G114Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G114Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G114Lo k) (G114Hi k)}

theorem glue114
    (h1 : ∀ x ∈ P57Box, 0 < f263 x)
    (h2 : ∀ x ∈ P58Box, 0 < f263 x) :
    ∀ x ∈ G114Box, 0 < f263 x := by
  intro x hx
  simp only [G114Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G114Lo, G114Hi, P57LoR, P57HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G114Lo, G114Hi, P58LoR, P58HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `110` (axis x6): box of `111` ∪ box of `114`. -/
noncomputable def G110Lo : Fin 3 → ℝ := ![((734033281041 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G110Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G110Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G110Lo k) (G110Hi k)}

theorem glue110
    (h1 : ∀ x ∈ G111Box, 0 < f263 x)
    (h2 : ∀ x ∈ G114Box, 0 < f263 x) :
    ∀ x ∈ G110Box, 0 < f263 x := by
  intro x hx
  simp only [G110Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G110Lo, G110Hi, G111Lo, G111Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G110Lo, G110Hi, G114Lo, G114Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `104` (axis x4): box of `105` ∪ box of `110`. -/
noncomputable def G104Lo : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G104Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G104Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G104Lo k) (G104Hi k)}

theorem glue104
    (h1 : ∀ x ∈ G105Box, 0 < f263 x)
    (h2 : ∀ x ∈ G110Box, 0 < f263 x) :
    ∀ x ∈ G104Box, 0 < f263 x := by
  intro x hx
  simp only [G104Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((734033281041 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G104Lo, G104Hi, G105Lo, G105Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((734033281041 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G104Lo, G104Hi, G110Lo, G110Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `88` (axis x5): box of `89` ∪ box of `104`. -/
noncomputable def G88Lo : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), (4 : ℝ), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G88Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G88Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G88Lo k) (G88Hi k)}

theorem glue88
    (h1 : ∀ x ∈ G89Box, 0 < f263 x)
    (h2 : ∀ x ∈ G104Box, 0 < f263 x) :
    ∀ x ∈ G88Box, 0 < f263 x := by
  intro x hx
  simp only [G88Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G88Lo, G88Hi, G89Lo, G89Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G88Lo, G88Hi, G104Lo, G104Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `60` (axis x6): box of `61` ∪ box of `88`. -/
noncomputable def G60Lo : Fin 3 → ℝ := ![((1728126141089 : ℝ) / 320000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G60Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G60Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G60Lo k) (G60Hi k)}

theorem glue60
    (h1 : ∀ x ∈ G61Box, 0 < f263 x)
    (h2 : ∀ x ∈ G88Box, 0 < f263 x) :
    ∀ x ∈ G60Box, 0 < f263 x := by
  intro x hx
  simp only [G60Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((444132549521 : ℝ) / 80000000000)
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
    have hc' : ((444132549521 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G60Lo, G60Hi, G88Lo, G88Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `0` (axis x4): box of `1` ∪ box of `60`. -/
noncomputable def G0Lo : Fin 3 → ℝ := ![((757106009031 : ℝ) / 160000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G0Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G0Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G0Lo k) (G0Hi k)}

theorem glue0
    (h1 : ∀ x ∈ G1Box, 0 < f263 x)
    (h2 : ∀ x ∈ G60Box, 0 < f263 x) :
    ∀ x ∈ G0Box, 0 < f263 x := by
  intro x hx
  simp only [G0Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1728126141089 : ℝ) / 320000000000)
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
    have hc' : ((1728126141089 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G0Lo, G0Hi, G60Lo, G60Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- **The whole tree**: `0 < f263` on the cell root box
(59 pass leaves + 58 glue, applied bottom-up). -/
theorem cell3_root  : ∀ x ∈ G0Box, 0 < f263 x :=
  glue0 (glue1 (glue2 (glue3 (glue4 (glue5 (glue6 (P0leaf) (P1leaf)) (P2leaf)) (glue10 (P3leaf) (P4leaf))) (glue13 (glue14 (P5leaf) (P6leaf)) (glue17 (P7leaf) (P8leaf)))) (glue20 (glue21 (glue22 (P9leaf) (P10leaf)) (glue25 (P11leaf) (P12leaf))) (glue28 (P13leaf) (P14leaf)))) (glue31 (glue32 (glue33 (glue34 (P15leaf) (P16leaf)) (glue37 (P17leaf) (P18leaf))) (glue40 (glue41 (P19leaf) (P20leaf)) (glue44 (P21leaf) (P22leaf)))) (glue47 (glue48 (glue49 (P23leaf) (P24leaf)) (glue52 (P25leaf) (P26leaf))) (glue55 (P27leaf) (glue57 (P28leaf) (P29leaf)))))) (glue60 (glue61 (glue62 (glue63 (glue64 (P30leaf) (P31leaf)) (glue67 (P32leaf) (P33leaf))) (glue70 (glue71 (P34leaf) (P35leaf)) (glue74 (P36leaf) (P37leaf)))) (glue77 (glue78 (P38leaf) (P39leaf)) (glue81 (glue82 (P40leaf) (P41leaf)) (glue85 (P42leaf) (P43leaf))))) (glue88 (glue89 (glue90 (glue91 (P44leaf) (P45leaf)) (glue94 (P46leaf) (P47leaf))) (glue97 (glue98 (P48leaf) (P49leaf)) (glue101 (P50leaf) (P51leaf)))) (glue104 (glue105 (P52leaf) (glue107 (P53leaf) (P54leaf))) (glue110 (glue111 (P55leaf) (P56leaf)) (glue114 (P57leaf) (P58leaf))))))

#print axioms cell3_root

/-- **The tree in the bank-reduction `hcell` shape** (the same literals). -/
theorem cell3_hcell  : ∀ x : Fin 3 → ℝ,
    x 0 ∈ Set.Icc (((757106009031 : ℝ) / 160000000000)) (((485510066029 : ℝ) / 80000000000)) ∧
    x 1 ∈ Set.Icc ((4 : ℝ)) (((1611020132059 : ℝ) / 320000000000)) ∧
    x 2 ∈ Set.Icc (((402755033013 : ℝ) / 80000000000)) (((485510066029 : ℝ) / 80000000000)) →
    0 < f263 x := by
  intro x hx
  refine cell3_root  x ?_
  intro k
  fin_cases k
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2

#print axioms cell3_hcell


end Wt0Sib.C3
end Kepler.Text.TaylorSecond
