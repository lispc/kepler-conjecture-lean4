/-
wt0 sibling-cell glue (prep-QZECFIC wt0,1) — lane `wt0-cells7-r1-w1`.

Each glue node is one 1-D split of the reconstructed bisection tree: the
parent box is the union of the two children boxes, so the parent's
`f263`-positivity follows from the children's.  No arithmetic.
-/
import Kepler.Text.TaylorSecond.Wt0W.Cell1Passes1
import Kepler.Text.TaylorSecond.Wt0W.Cell1Passes2
import Kepler.Text.TaylorSecond.Wt0W.Cell1Passes3
import Kepler.Text.TaylorSecond.Wt0W.Cell1Passes4

namespace Kepler.Text.TaylorSecond
namespace Wt0Sib.C1

open Kepler.Text
open HOL2
open Wt0Jet
open NLI2
open Wt0GI
open Wt0GILeaf
open Wt0Cell

set_option autoImplicit false


/-- glue `7` (axis x5): box of `8` ∪ box of `9`. -/
noncomputable def G7Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((815854445153 : ℝ) / 160000000000), (4 : ℝ)]
noncomputable def G7Hi : Fin 3 → ℝ := ![((192027522277 : ℝ) / 40000000000), ((423443791267 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G7Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G7Lo k) (G7Hi k)}

theorem glue7
    (h1 : ∀ x ∈ P1Box, 0 < f263 x)
    (h2 : ∀ x ∈ P2Box, 0 < f263 x) :
    ∀ x ∈ G7Box, 0 < f263 x := by
  intro x hx
  simp only [G7Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((20654970607 : ℝ) / 4000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G7Lo, G7Hi, P1LoR, P1HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((20654970607 : ℝ) / 4000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G7Lo, G7Hi, P2LoR, P2HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `5` (axis x5): box of `6` ∪ box of `7`. -/
noncomputable def G5Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G5Hi : Fin 3 → ℝ := ![((192027522277 : ℝ) / 40000000000), ((423443791267 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G5Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G5Lo k) (G5Hi k)}

theorem glue5
    (h1 : ∀ x ∈ P0Box, 0 < f263 x)
    (h2 : ∀ x ∈ G7Box, 0 < f263 x) :
    ∀ x ∈ G5Box, 0 < f263 x := by
  intro x hx
  simp only [G5Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((815854445153 : ℝ) / 160000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G5Lo, G5Hi, P0LoR, P0HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((815854445153 : ℝ) / 160000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G5Lo, G5Hi, G7Lo, G7Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `4` (axis x4): box of `5` ∪ box of `10`. -/
noncomputable def G4Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G4Hi : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G4Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G4Lo k) (G4Hi k)}

theorem glue4
    (h1 : ∀ x ∈ G5Box, 0 < f263 x)
    (h2 : ∀ x ∈ P3Box, 0 < f263 x) :
    ∀ x ∈ G4Box, 0 < f263 x := by
  intro x hx
  simp only [G4Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((192027522277 : ℝ) / 40000000000)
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
    have hc' : ((192027522277 : ℝ) / 40000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G4Lo, G4Hi, P3LoR, P3HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `13` (axis x6): box of `14` ∪ box of `15`. -/
noncomputable def G13Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((402755033013 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G13Hi : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G13Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G13Lo k) (G13Hi k)}

theorem glue13
    (h1 : ∀ x ∈ P5Box, 0 < f263 x)
    (h2 : ∀ x ∈ P6Box, 0 < f263 x) :
    ∀ x ∈ G13Box, 0 < f263 x := by
  intro x hx
  simp only [G13Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G13Lo, G13Hi, P5LoR, P5HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G13Lo, G13Hi, P6LoR, P6HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `11` (axis x6): box of `12` ∪ box of `13`. -/
noncomputable def G11Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((402755033013 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G11Hi : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G11Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G11Lo k) (G11Hi k)}

theorem glue11
    (h1 : ∀ x ∈ P4Box, 0 < f263 x)
    (h2 : ∀ x ∈ G13Box, 0 < f263 x) :
    ∀ x ∈ G11Box, 0 < f263 x := by
  intro x hx
  simp only [G11Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G11Lo, G11Hi, P4LoR, P4HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G11Lo, G11Hi, G13Lo, G13Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `3` (axis x6): box of `4` ∪ box of `11`. -/
noncomputable def G3Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G3Hi : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G3Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G3Lo k) (G3Hi k)}

theorem glue3
    (h1 : ∀ x ∈ G4Box, 0 < f263 x)
    (h2 : ∀ x ∈ G11Box, 0 < f263 x) :
    ∀ x ∈ G3Box, 0 < f263 x := by
  intro x hx
  simp only [G3Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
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
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G3Lo, G3Hi, G11Lo, G11Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `20` (axis x6): box of `21` ∪ box of `22`. -/
noncomputable def G20Lo : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((402755033013 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G20Hi : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G20Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G20Lo k) (G20Hi k)}

theorem glue20
    (h1 : ∀ x ∈ P8Box, 0 < f263 x)
    (h2 : ∀ x ∈ P9Box, 0 < f263 x) :
    ∀ x ∈ G20Box, 0 < f263 x := by
  intro x hx
  simp only [G20Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G20Lo, G20Hi, P9LoR, P9HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `18` (axis x6): box of `19` ∪ box of `20`. -/
noncomputable def G18Lo : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G18Hi : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G18Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G18Lo k) (G18Hi k)}

theorem glue18
    (h1 : ∀ x ∈ P7Box, 0 < f263 x)
    (h2 : ∀ x ∈ G20Box, 0 < f263 x) :
    ∀ x ∈ G18Box, 0 < f263 x := by
  intro x hx
  simp only [G18Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G18Lo, G18Hi, P7LoR, P7HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G18Lo, G18Hi, G20Lo, G20Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `25` (axis x6): box of `26` ∪ box of `27`. -/
noncomputable def G25Lo : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((402755033013 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G25Hi : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G25Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G25Lo k) (G25Hi k)}

theorem glue25
    (h1 : ∀ x ∈ P11Box, 0 < f263 x)
    (h2 : ∀ x ∈ P12Box, 0 < f263 x) :
    ∀ x ∈ G25Box, 0 < f263 x := by
  intro x hx
  simp only [G25Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G25Lo, G25Hi, P12LoR, P12HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `23` (axis x6): box of `24` ∪ box of `25`. -/
noncomputable def G23Lo : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G23Hi : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G23Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G23Lo k) (G23Hi k)}

theorem glue23
    (h1 : ∀ x ∈ P10Box, 0 < f263 x)
    (h2 : ∀ x ∈ G25Box, 0 < f263 x) :
    ∀ x ∈ G23Box, 0 < f263 x := by
  intro x hx
  simp only [G23Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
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
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G23Lo, G23Hi, G25Lo, G25Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `17` (axis x4): box of `18` ∪ box of `23`. -/
noncomputable def G17Lo : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G17Hi : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G17Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G17Lo k) (G17Hi k)}

theorem glue17
    (h1 : ∀ x ∈ G18Box, 0 < f263 x)
    (h2 : ∀ x ∈ G23Box, 0 < f263 x) :
    ∀ x ∈ G17Box, 0 < f263 x := by
  intro x hx
  simp only [G17Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1710143072173 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G17Lo, G17Hi, G18Lo, G18Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1710143072173 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G17Lo, G17Hi, G23Lo, G23Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `29` (axis x6): box of `30` ∪ box of `31`. -/
noncomputable def G29Lo : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G29Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((423443791267 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
def G29Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G29Lo k) (G29Hi k)}

theorem glue29
    (h1 : ∀ x ∈ P13Box, 0 < f263 x)
    (h2 : ∀ x ∈ P14Box, 0 < f263 x) :
    ∀ x ∈ G29Box, 0 < f263 x := by
  intro x hx
  simp only [G29Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G29Lo, G29Hi, P13LoR, P13HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G29Lo, G29Hi, P14LoR, P14HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `32` (axis x6): box of `33` ∪ box of `34`. -/
noncomputable def G32Lo : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((402755033013 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G32Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((423443791267 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G32Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G32Lo k) (G32Hi k)}

theorem glue32
    (h1 : ∀ x ∈ P15Box, 0 < f263 x)
    (h2 : ∀ x ∈ P16Box, 0 < f263 x) :
    ∀ x ∈ G32Box, 0 < f263 x := by
  intro x hx
  simp only [G32Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G32Lo, G32Hi, P15LoR, P15HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G32Lo, G32Hi, P16LoR, P16HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `28` (axis x6): box of `29` ∪ box of `32`. -/
noncomputable def G28Lo : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G28Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((423443791267 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G28Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G28Lo k) (G28Hi k)}

theorem glue28
    (h1 : ∀ x ∈ G29Box, 0 < f263 x)
    (h2 : ∀ x ∈ G32Box, 0 < f263 x) :
    ∀ x ∈ G28Box, 0 < f263 x := by
  intro x hx
  simp only [G28Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G28Lo, G28Hi, G32Lo, G32Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `16` (axis x4): box of `17` ∪ box of `28`. -/
noncomputable def G16Lo : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G16Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((423443791267 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G16Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G16Lo k) (G16Hi k)}

theorem glue16
    (h1 : ∀ x ∈ G17Box, 0 < f263 x)
    (h2 : ∀ x ∈ G28Box, 0 < f263 x) :
    ∀ x ∈ G16Box, 0 < f263 x := by
  intro x hx
  simp only [G16Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3652183336289 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G16Lo, G16Hi, G17Lo, G17Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3652183336289 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G16Lo, G16Hi, G28Lo, G28Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `2` (axis x4): box of `3` ∪ box of `16`. -/
noncomputable def G2Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G2Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((423443791267 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G2Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G2Lo k) (G2Hi k)}

theorem glue2
    (h1 : ∀ x ∈ G3Box, 0 < f263 x)
    (h2 : ∀ x ∈ G16Box, 0 < f263 x) :
    ∀ x ∈ G2Box, 0 < f263 x := by
  intro x hx
  simp only [G2Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3188388952403 : ℝ) / 640000000000)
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
    have hc' : ((3188388952403 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G2Lo, G2Hi, G16Lo, G16Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `38` (axis x4): box of `39` ∪ box of `40`. -/
noncomputable def G38Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((423443791267 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G38Hi : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G38Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G38Lo k) (G38Hi k)}

theorem glue38
    (h1 : ∀ x ∈ P17Box, 0 < f263 x)
    (h2 : ∀ x ∈ P18Box, 0 < f263 x) :
    ∀ x ∈ G38Box, 0 < f263 x := by
  intro x hx
  simp only [G38Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((192027522277 : ℝ) / 40000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G38Lo, G38Hi, P17LoR, P17HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((192027522277 : ℝ) / 40000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G38Lo, G38Hi, P18LoR, P18HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `43` (axis x6): box of `44` ∪ box of `45`. -/
noncomputable def G43Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((423443791267 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G43Hi : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G43Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G43Lo k) (G43Hi k)}

theorem glue43
    (h1 : ∀ x ∈ P20Box, 0 < f263 x)
    (h2 : ∀ x ∈ P21Box, 0 < f263 x) :
    ∀ x ∈ G43Box, 0 < f263 x := by
  intro x hx
  simp only [G43Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G43Lo, G43Hi, P20LoR, P20HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G43Lo, G43Hi, P21LoR, P21HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `41` (axis x6): box of `42` ∪ box of `43`. -/
noncomputable def G41Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((423443791267 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G41Hi : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G41Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G41Lo k) (G41Hi k)}

theorem glue41
    (h1 : ∀ x ∈ P19Box, 0 < f263 x)
    (h2 : ∀ x ∈ G43Box, 0 < f263 x) :
    ∀ x ∈ G41Box, 0 < f263 x := by
  intro x hx
  simp only [G41Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G41Lo, G41Hi, G43Lo, G43Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `37` (axis x6): box of `38` ∪ box of `41`. -/
noncomputable def G37Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((423443791267 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G37Hi : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G37Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G37Lo k) (G37Hi k)}

theorem glue37
    (h1 : ∀ x ∈ G38Box, 0 < f263 x)
    (h2 : ∀ x ∈ G41Box, 0 < f263 x) :
    ∀ x ∈ G37Box, 0 < f263 x := by
  intro x hx
  simp only [G37Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G37Lo, G37Hi, G38Lo, G38Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G37Lo, G37Hi, G41Lo, G41Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `48` (axis x6): box of `49` ∪ box of `50`. -/
noncomputable def G48Lo : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G48Hi : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G48Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G48Lo k) (G48Hi k)}

theorem glue48
    (h1 : ∀ x ∈ P23Box, 0 < f263 x)
    (h2 : ∀ x ∈ P24Box, 0 < f263 x) :
    ∀ x ∈ G48Box, 0 < f263 x := by
  intro x hx
  simp only [G48Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G48Lo, G48Hi, P23LoR, P23HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G48Lo, G48Hi, P24LoR, P24HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `46` (axis x6): box of `47` ∪ box of `48`. -/
noncomputable def G46Lo : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G46Hi : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G46Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G46Lo k) (G46Hi k)}

theorem glue46
    (h1 : ∀ x ∈ P22Box, 0 < f263 x)
    (h2 : ∀ x ∈ G48Box, 0 < f263 x) :
    ∀ x ∈ G46Box, 0 < f263 x := by
  intro x hx
  simp only [G46Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G46Lo, G46Hi, P22LoR, P22HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G46Lo, G46Hi, G48Lo, G48Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `36` (axis x4): box of `37` ∪ box of `46`. -/
noncomputable def G36Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((423443791267 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G36Hi : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G36Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G36Lo k) (G36Hi k)}

theorem glue36
    (h1 : ∀ x ∈ G37Box, 0 < f263 x)
    (h2 : ∀ x ∈ G46Box, 0 < f263 x) :
    ∀ x ∈ G36Box, 0 < f263 x := by
  intro x hx
  simp only [G36Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3188388952403 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G36Lo, G36Hi, G37Lo, G37Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3188388952403 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G36Lo, G36Hi, G46Lo, G46Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `54` (axis x6): box of `55` ∪ box of `56`. -/
noncomputable def G54Lo : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G54Hi : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G54Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G54Lo k) (G54Hi k)}

theorem glue54
    (h1 : ∀ x ∈ P26Box, 0 < f263 x)
    (h2 : ∀ x ∈ P27Box, 0 < f263 x) :
    ∀ x ∈ G54Box, 0 < f263 x := by
  intro x hx
  simp only [G54Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G54Lo, G54Hi, P26LoR, P26HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G54Lo, G54Hi, P27LoR, P27HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `52` (axis x6): box of `53` ∪ box of `54`. -/
noncomputable def G52Lo : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G52Hi : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G52Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G52Lo k) (G52Hi k)}

theorem glue52
    (h1 : ∀ x ∈ P25Box, 0 < f263 x)
    (h2 : ∀ x ∈ G54Box, 0 < f263 x) :
    ∀ x ∈ G52Box, 0 < f263 x := by
  intro x hx
  simp only [G52Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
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
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G52Lo, G52Hi, G54Lo, G54Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `58` (axis x6): box of `59` ∪ box of `60`. -/
noncomputable def G58Lo : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G58Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
def G58Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G58Lo k) (G58Hi k)}

theorem glue58
    (h1 : ∀ x ∈ P28Box, 0 < f263 x)
    (h2 : ∀ x ∈ P29Box, 0 < f263 x) :
    ∀ x ∈ G58Box, 0 < f263 x := by
  intro x hx
  simp only [G58Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G58Lo, G58Hi, P28LoR, P28HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G58Lo, G58Hi, P29LoR, P29HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `61` (axis x6): box of `62` ∪ box of `63`. -/
noncomputable def G61Lo : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G61Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G61Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G61Lo k) (G61Hi k)}

theorem glue61
    (h1 : ∀ x ∈ P30Box, 0 < f263 x)
    (h2 : ∀ x ∈ P31Box, 0 < f263 x) :
    ∀ x ∈ G61Box, 0 < f263 x := by
  intro x hx
  simp only [G61Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G61Lo, G61Hi, P30LoR, P30HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G61Lo, G61Hi, P31LoR, P31HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `57` (axis x6): box of `58` ∪ box of `61`. -/
noncomputable def G57Lo : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G57Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G57Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G57Lo k) (G57Hi k)}

theorem glue57
    (h1 : ∀ x ∈ G58Box, 0 < f263 x)
    (h2 : ∀ x ∈ G61Box, 0 < f263 x) :
    ∀ x ∈ G57Box, 0 < f263 x := by
  intro x hx
  simp only [G57Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G57Lo, G57Hi, G58Lo, G58Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G57Lo, G57Hi, G61Lo, G61Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `51` (axis x4): box of `52` ∪ box of `57`. -/
noncomputable def G51Lo : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G51Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G51Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G51Lo k) (G51Hi k)}

theorem glue51
    (h1 : ∀ x ∈ G52Box, 0 < f263 x)
    (h2 : ∀ x ∈ G57Box, 0 < f263 x) :
    ∀ x ∈ G51Box, 0 < f263 x := by
  intro x hx
  simp only [G51Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3652183336289 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G51Lo, G51Hi, G52Lo, G52Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3652183336289 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G51Lo, G51Hi, G57Lo, G57Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `35` (axis x4): box of `36` ∪ box of `51`. -/
noncomputable def G35Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((423443791267 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G35Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G35Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G35Lo k) (G35Hi k)}

theorem glue35
    (h1 : ∀ x ∈ G36Box, 0 < f263 x)
    (h2 : ∀ x ∈ G51Box, 0 < f263 x) :
    ∀ x ∈ G35Box, 0 < f263 x := by
  intro x hx
  simp only [G35Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1710143072173 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G35Lo, G35Hi, G36Lo, G36Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1710143072173 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G35Lo, G35Hi, G51Lo, G51Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `1` (axis x5): box of `2` ∪ box of `35`. -/
noncomputable def G1Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G1Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G1Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G1Lo k) (G1Hi k)}

theorem glue1
    (h1 : ∀ x ∈ G2Box, 0 < f263 x)
    (h2 : ∀ x ∈ G35Box, 0 < f263 x) :
    ∀ x ∈ G1Box, 0 < f263 x := by
  intro x hx
  simp only [G1Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((423443791267 : ℝ) / 80000000000)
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
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G1Lo, G1Hi, G35Lo, G35Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `68` (axis x4): box of `69` ∪ box of `70`. -/
noncomputable def G68Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((444132549521 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G68Hi : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000), ((272551006603 : ℝ) / 64000000000)]
def G68Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G68Lo k) (G68Hi k)}

theorem glue68
    (h1 : ∀ x ∈ P32Box, 0 < f263 x)
    (h2 : ∀ x ∈ P33Box, 0 < f263 x) :
    ∀ x ∈ G68Box, 0 < f263 x := by
  intro x hx
  simp only [G68Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((192027522277 : ℝ) / 40000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G68Lo, G68Hi, P32LoR, P32HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((192027522277 : ℝ) / 40000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G68Lo, G68Hi, P33LoR, P33HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `73` (axis x6): box of `74` ∪ box of `75`. -/
noncomputable def G73Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((444132549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G73Hi : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000), ((1611020132059 : ℝ) / 320000000000)]
def G73Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G73Lo k) (G73Hi k)}

theorem glue73
    (h1 : ∀ x ∈ P35Box, 0 < f263 x)
    (h2 : ∀ x ∈ P36Box, 0 < f263 x) :
    ∀ x ∈ G73Box, 0 < f263 x := by
  intro x hx
  simp only [G73Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G73Lo, G73Hi, P35LoR, P35HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G73Lo, G73Hi, P36LoR, P36HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `71` (axis x6): box of `72` ∪ box of `73`. -/
noncomputable def G71Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((444132549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G71Hi : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000), ((1611020132059 : ℝ) / 320000000000)]
def G71Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G71Lo k) (G71Hi k)}

theorem glue71
    (h1 : ∀ x ∈ P34Box, 0 < f263 x)
    (h2 : ∀ x ∈ G73Box, 0 < f263 x) :
    ∀ x ∈ G71Box, 0 < f263 x := by
  intro x hx
  simp only [G71Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G71Lo, G71Hi, G73Lo, G73Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `67` (axis x6): box of `68` ∪ box of `71`. -/
noncomputable def G67Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((444132549521 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G67Hi : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000), ((1611020132059 : ℝ) / 320000000000)]
def G67Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G67Lo k) (G67Hi k)}

theorem glue67
    (h1 : ∀ x ∈ G68Box, 0 < f263 x)
    (h2 : ∀ x ∈ G71Box, 0 < f263 x) :
    ∀ x ∈ G67Box, 0 < f263 x := by
  intro x hx
  simp only [G67Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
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
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G67Lo, G67Hi, G71Lo, G71Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `77` (axis x6): box of `78` ∪ box of `79`. -/
noncomputable def G77Lo : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G77Hi : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000), ((2891020132059 : ℝ) / 640000000000)]
def G77Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G77Lo k) (G77Hi k)}

theorem glue77
    (h1 : ∀ x ∈ P37Box, 0 < f263 x)
    (h2 : ∀ x ∈ P38Box, 0 < f263 x) :
    ∀ x ∈ G77Box, 0 < f263 x := by
  intro x hx
  simp only [G77Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G77Lo, G77Hi, P37LoR, P37HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G77Lo, G77Hi, P38LoR, P38HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `80` (axis x6): box of `81` ∪ box of `82`. -/
noncomputable def G80Lo : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G80Hi : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000), ((1611020132059 : ℝ) / 320000000000)]
def G80Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G80Lo k) (G80Hi k)}

theorem glue80
    (h1 : ∀ x ∈ P39Box, 0 < f263 x)
    (h2 : ∀ x ∈ P40Box, 0 < f263 x) :
    ∀ x ∈ G80Box, 0 < f263 x := by
  intro x hx
  simp only [G80Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G80Lo, G80Hi, P39LoR, P39HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G80Lo, G80Hi, P40LoR, P40HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `76` (axis x6): box of `77` ∪ box of `80`. -/
noncomputable def G76Lo : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G76Hi : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000), ((1611020132059 : ℝ) / 320000000000)]
def G76Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G76Lo k) (G76Hi k)}

theorem glue76
    (h1 : ∀ x ∈ G77Box, 0 < f263 x)
    (h2 : ∀ x ∈ G80Box, 0 < f263 x) :
    ∀ x ∈ G76Box, 0 < f263 x := by
  intro x hx
  simp only [G76Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G76Lo, G76Hi, G77Lo, G77Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G76Lo, G76Hi, G80Lo, G80Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `66` (axis x4): box of `67` ∪ box of `76`. -/
noncomputable def G66Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((444132549521 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G66Hi : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000), ((1611020132059 : ℝ) / 320000000000)]
def G66Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G66Lo k) (G66Hi k)}

theorem glue66
    (h1 : ∀ x ∈ G67Box, 0 < f263 x)
    (h2 : ∀ x ∈ G76Box, 0 < f263 x) :
    ∀ x ∈ G66Box, 0 < f263 x := by
  intro x hx
  simp only [G66Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3188388952403 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G66Lo, G66Hi, G67Lo, G67Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3188388952403 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G66Lo, G66Hi, G76Lo, G76Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `85` (axis x6): box of `86` ∪ box of `87`. -/
noncomputable def G85Lo : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G85Hi : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000), ((2891020132059 : ℝ) / 640000000000)]
def G85Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G85Lo k) (G85Hi k)}

theorem glue85
    (h1 : ∀ x ∈ P41Box, 0 < f263 x)
    (h2 : ∀ x ∈ P42Box, 0 < f263 x) :
    ∀ x ∈ G85Box, 0 < f263 x := by
  intro x hx
  simp only [G85Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G85Lo, G85Hi, P41LoR, P41HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G85Lo, G85Hi, P42LoR, P42HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `88` (axis x6): box of `89` ∪ box of `90`. -/
noncomputable def G88Lo : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G88Hi : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000), ((1611020132059 : ℝ) / 320000000000)]
def G88Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G88Lo k) (G88Hi k)}

theorem glue88
    (h1 : ∀ x ∈ P43Box, 0 < f263 x)
    (h2 : ∀ x ∈ P44Box, 0 < f263 x) :
    ∀ x ∈ G88Box, 0 < f263 x := by
  intro x hx
  simp only [G88Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G88Lo, G88Hi, P43LoR, P43HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G88Lo, G88Hi, P44LoR, P44HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `84` (axis x6): box of `85` ∪ box of `88`. -/
noncomputable def G84Lo : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G84Hi : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000), ((1611020132059 : ℝ) / 320000000000)]
def G84Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G84Lo k) (G84Hi k)}

theorem glue84
    (h1 : ∀ x ∈ G85Box, 0 < f263 x)
    (h2 : ∀ x ∈ G88Box, 0 < f263 x) :
    ∀ x ∈ G84Box, 0 < f263 x := by
  intro x hx
  simp only [G84Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G84Lo, G84Hi, G88Lo, G88Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `92` (axis x6): box of `93` ∪ box of `94`. -/
noncomputable def G92Lo : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G92Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((18592852311 : ℝ) / 3200000000), ((2891020132059 : ℝ) / 640000000000)]
def G92Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G92Lo k) (G92Hi k)}

theorem glue92
    (h1 : ∀ x ∈ P45Box, 0 < f263 x)
    (h2 : ∀ x ∈ P46Box, 0 < f263 x) :
    ∀ x ∈ G92Box, 0 < f263 x := by
  intro x hx
  simp only [G92Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G92Lo, G92Hi, P45LoR, P45HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G92Lo, G92Hi, P46LoR, P46HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `95` (axis x6): box of `96` ∪ box of `97`. -/
noncomputable def G95Lo : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G95Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((18592852311 : ℝ) / 3200000000), ((1611020132059 : ℝ) / 320000000000)]
def G95Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G95Lo k) (G95Hi k)}

theorem glue95
    (h1 : ∀ x ∈ P47Box, 0 < f263 x)
    (h2 : ∀ x ∈ P48Box, 0 < f263 x) :
    ∀ x ∈ G95Box, 0 < f263 x := by
  intro x hx
  simp only [G95Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G95Lo, G95Hi, P47LoR, P47HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G95Lo, G95Hi, P48LoR, P48HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `91` (axis x6): box of `92` ∪ box of `95`. -/
noncomputable def G91Lo : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G91Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((18592852311 : ℝ) / 3200000000), ((1611020132059 : ℝ) / 320000000000)]
def G91Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G91Lo k) (G91Hi k)}

theorem glue91
    (h1 : ∀ x ∈ G92Box, 0 < f263 x)
    (h2 : ∀ x ∈ G95Box, 0 < f263 x) :
    ∀ x ∈ G91Box, 0 < f263 x := by
  intro x hx
  simp only [G91Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G91Lo, G91Hi, G92Lo, G92Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G91Lo, G91Hi, G95Lo, G95Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `83` (axis x4): box of `84` ∪ box of `91`. -/
noncomputable def G83Lo : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G83Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((18592852311 : ℝ) / 3200000000), ((1611020132059 : ℝ) / 320000000000)]
def G83Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G83Lo k) (G83Hi k)}

theorem glue83
    (h1 : ∀ x ∈ G84Box, 0 < f263 x)
    (h2 : ∀ x ∈ G91Box, 0 < f263 x) :
    ∀ x ∈ G83Box, 0 < f263 x := by
  intro x hx
  simp only [G83Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3652183336289 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G83Lo, G83Hi, G84Lo, G84Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3652183336289 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G83Lo, G83Hi, G91Lo, G91Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `65` (axis x4): box of `66` ∪ box of `83`. -/
noncomputable def G65Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((444132549521 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G65Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((18592852311 : ℝ) / 3200000000), ((1611020132059 : ℝ) / 320000000000)]
def G65Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G65Lo k) (G65Hi k)}

theorem glue65
    (h1 : ∀ x ∈ G66Box, 0 < f263 x)
    (h2 : ∀ x ∈ G83Box, 0 < f263 x) :
    ∀ x ∈ G65Box, 0 < f263 x := by
  intro x hx
  simp only [G65Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1710143072173 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G65Lo, G65Hi, G66Lo, G66Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1710143072173 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G65Lo, G65Hi, G83Lo, G83Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `101` (axis x4): box of `102` ∪ box of `103`. -/
noncomputable def G101Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((18592852311 : ℝ) / 3200000000), (4 : ℝ)]
noncomputable def G101Hi : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G101Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G101Lo k) (G101Hi k)}

theorem glue101
    (h1 : ∀ x ∈ P49Box, 0 < f263 x)
    (h2 : ∀ x ∈ P50Box, 0 < f263 x) :
    ∀ x ∈ G101Box, 0 < f263 x := by
  intro x hx
  simp only [G101Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((192027522277 : ℝ) / 40000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G101Lo, G101Hi, P49LoR, P49HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((192027522277 : ℝ) / 40000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G101Lo, G101Hi, P50LoR, P50HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `106` (axis x6): box of `107` ∪ box of `108`. -/
noncomputable def G106Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((18592852311 : ℝ) / 3200000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G106Hi : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G106Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G106Lo k) (G106Hi k)}

theorem glue106
    (h1 : ∀ x ∈ P52Box, 0 < f263 x)
    (h2 : ∀ x ∈ P53Box, 0 < f263 x) :
    ∀ x ∈ G106Box, 0 < f263 x := by
  intro x hx
  simp only [G106Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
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
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G106Lo, G106Hi, P53LoR, P53HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `104` (axis x6): box of `105` ∪ box of `106`. -/
noncomputable def G104Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((18592852311 : ℝ) / 3200000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G104Hi : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G104Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G104Lo k) (G104Hi k)}

theorem glue104
    (h1 : ∀ x ∈ P51Box, 0 < f263 x)
    (h2 : ∀ x ∈ G106Box, 0 < f263 x) :
    ∀ x ∈ G104Box, 0 < f263 x := by
  intro x hx
  simp only [G104Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G104Lo, G104Hi, P51LoR, P51HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G104Lo, G104Hi, G106Lo, G106Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `100` (axis x6): box of `101` ∪ box of `104`. -/
noncomputable def G100Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((18592852311 : ℝ) / 3200000000), (4 : ℝ)]
noncomputable def G100Hi : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G100Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G100Lo k) (G100Hi k)}

theorem glue100
    (h1 : ∀ x ∈ G101Box, 0 < f263 x)
    (h2 : ∀ x ∈ G104Box, 0 < f263 x) :
    ∀ x ∈ G100Box, 0 < f263 x := by
  intro x hx
  simp only [G100Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G100Lo, G100Hi, G101Lo, G101Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G100Lo, G100Hi, G104Lo, G104Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `110` (axis x6): box of `111` ∪ box of `112`. -/
noncomputable def G110Lo : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000), (4 : ℝ)]
noncomputable def G110Hi : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
def G110Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G110Lo k) (G110Hi k)}

theorem glue110
    (h1 : ∀ x ∈ P54Box, 0 < f263 x)
    (h2 : ∀ x ∈ P55Box, 0 < f263 x) :
    ∀ x ∈ G110Box, 0 < f263 x := by
  intro x hx
  simp only [G110Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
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
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G110Lo, G110Hi, P55LoR, P55HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `113` (axis x6): box of `114` ∪ box of `115`. -/
noncomputable def G113Lo : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G113Hi : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G113Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G113Lo k) (G113Hi k)}

theorem glue113
    (h1 : ∀ x ∈ P56Box, 0 < f263 x)
    (h2 : ∀ x ∈ P57Box, 0 < f263 x) :
    ∀ x ∈ G113Box, 0 < f263 x := by
  intro x hx
  simp only [G113Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G113Lo, G113Hi, P56LoR, P56HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G113Lo, G113Hi, P57LoR, P57HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `109` (axis x6): box of `110` ∪ box of `113`. -/
noncomputable def G109Lo : Fin 3 → ℝ := ![((3188388952403 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000), (4 : ℝ)]
noncomputable def G109Hi : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G109Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G109Lo k) (G109Hi k)}

theorem glue109
    (h1 : ∀ x ∈ G110Box, 0 < f263 x)
    (h2 : ∀ x ∈ G113Box, 0 < f263 x) :
    ∀ x ∈ G109Box, 0 < f263 x := by
  intro x hx
  simp only [G109Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G109Lo, G109Hi, G113Lo, G113Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `99` (axis x4): box of `100` ∪ box of `109`. -/
noncomputable def G99Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((18592852311 : ℝ) / 3200000000), (4 : ℝ)]
noncomputable def G99Hi : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G99Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G99Lo k) (G99Hi k)}

theorem glue99
    (h1 : ∀ x ∈ G100Box, 0 < f263 x)
    (h2 : ∀ x ∈ G109Box, 0 < f263 x) :
    ∀ x ∈ G99Box, 0 < f263 x := by
  intro x hx
  simp only [G99Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3188388952403 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G99Lo, G99Hi, G100Lo, G100Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3188388952403 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G99Lo, G99Hi, G109Lo, G109Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `118` (axis x6): box of `119` ∪ box of `120`. -/
noncomputable def G118Lo : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000), (4 : ℝ)]
noncomputable def G118Hi : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
def G118Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G118Lo k) (G118Hi k)}

theorem glue118
    (h1 : ∀ x ∈ P58Box, 0 < f263 x)
    (h2 : ∀ x ∈ P59Box, 0 < f263 x) :
    ∀ x ∈ G118Box, 0 < f263 x := by
  intro x hx
  simp only [G118Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G118Lo, G118Hi, P58LoR, P58HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G118Lo, G118Hi, P59LoR, P59HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `121` (axis x6): box of `122` ∪ box of `123`. -/
noncomputable def G121Lo : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G121Hi : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G121Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G121Lo k) (G121Hi k)}

theorem glue121
    (h1 : ∀ x ∈ P60Box, 0 < f263 x)
    (h2 : ∀ x ∈ P61Box, 0 < f263 x) :
    ∀ x ∈ G121Box, 0 < f263 x := by
  intro x hx
  simp only [G121Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G121Lo, G121Hi, P60LoR, P60HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G121Lo, G121Hi, P61LoR, P61HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `117` (axis x6): box of `118` ∪ box of `121`. -/
noncomputable def G117Lo : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000), (4 : ℝ)]
noncomputable def G117Hi : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G117Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G117Lo k) (G117Hi k)}

theorem glue117
    (h1 : ∀ x ∈ G118Box, 0 < f263 x)
    (h2 : ∀ x ∈ G121Box, 0 < f263 x) :
    ∀ x ∈ G117Box, 0 < f263 x := by
  intro x hx
  simp only [G117Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G117Lo, G117Hi, G118Lo, G118Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G117Lo, G117Hi, G121Lo, G121Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `125` (axis x6): box of `126` ∪ box of `127`. -/
noncomputable def G125Lo : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000), (4 : ℝ)]
noncomputable def G125Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
def G125Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G125Lo k) (G125Hi k)}

theorem glue125
    (h1 : ∀ x ∈ P62Box, 0 < f263 x)
    (h2 : ∀ x ∈ P63Box, 0 < f263 x) :
    ∀ x ∈ G125Box, 0 < f263 x := by
  intro x hx
  simp only [G125Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G125Lo, G125Hi, P62LoR, P62HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G125Lo, G125Hi, P63LoR, P63HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `128` (axis x6): box of `129` ∪ box of `130`. -/
noncomputable def G128Lo : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G128Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G128Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G128Lo k) (G128Hi k)}

theorem glue128
    (h1 : ∀ x ∈ P64Box, 0 < f263 x)
    (h2 : ∀ x ∈ P65Box, 0 < f263 x) :
    ∀ x ∈ G128Box, 0 < f263 x := by
  intro x hx
  simp only [G128Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G128Lo, G128Hi, P64LoR, P64HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G128Lo, G128Hi, P65LoR, P65HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `124` (axis x6): box of `125` ∪ box of `128`. -/
noncomputable def G124Lo : Fin 3 → ℝ := ![((3652183336289 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000), (4 : ℝ)]
noncomputable def G124Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G124Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G124Lo k) (G124Hi k)}

theorem glue124
    (h1 : ∀ x ∈ G125Box, 0 < f263 x)
    (h2 : ∀ x ∈ G128Box, 0 < f263 x) :
    ∀ x ∈ G124Box, 0 < f263 x := by
  intro x hx
  simp only [G124Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G124Lo, G124Hi, G128Lo, G128Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `116` (axis x4): box of `117` ∪ box of `124`. -/
noncomputable def G116Lo : Fin 3 → ℝ := ![((1710143072173 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000), (4 : ℝ)]
noncomputable def G116Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G116Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G116Lo k) (G116Hi k)}

theorem glue116
    (h1 : ∀ x ∈ G117Box, 0 < f263 x)
    (h2 : ∀ x ∈ G124Box, 0 < f263 x) :
    ∀ x ∈ G116Box, 0 < f263 x := by
  intro x hx
  simp only [G116Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3652183336289 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G116Lo, G116Hi, G117Lo, G117Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3652183336289 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G116Lo, G116Hi, G124Lo, G124Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `98` (axis x4): box of `99` ∪ box of `116`. -/
noncomputable def G98Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((18592852311 : ℝ) / 3200000000), (4 : ℝ)]
noncomputable def G98Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G98Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G98Lo k) (G98Hi k)}

theorem glue98
    (h1 : ∀ x ∈ G99Box, 0 < f263 x)
    (h2 : ∀ x ∈ G116Box, 0 < f263 x) :
    ∀ x ∈ G98Box, 0 < f263 x := by
  intro x hx
  simp only [G98Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1710143072173 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G98Lo, G98Hi, G99Lo, G99Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1710143072173 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G98Lo, G98Hi, G116Lo, G116Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `64` (axis x5): box of `65` ∪ box of `98`. -/
noncomputable def G64Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((444132549521 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G64Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G64Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G64Lo k) (G64Hi k)}

theorem glue64
    (h1 : ∀ x ∈ G65Box, 0 < f263 x)
    (h2 : ∀ x ∈ G98Box, 0 < f263 x) :
    ∀ x ∈ G64Box, 0 < f263 x := by
  intro x hx
  simp only [G64Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G64Lo, G64Hi, G65Lo, G65Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G64Lo, G64Hi, G98Lo, G98Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `0` (axis x5): box of `1` ∪ box of `64`. -/
noncomputable def G0Lo : Fin 3 → ℝ := ![((147824588023 : ℝ) / 32000000000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G0Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G0Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G0Lo k) (G0Hi k)}

theorem glue0
    (h1 : ∀ x ∈ G1Box, 0 < f263 x)
    (h2 : ∀ x ∈ G64Box, 0 < f263 x) :
    ∀ x ∈ G0Box, 0 < f263 x := by
  intro x hx
  simp only [G0Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((444132549521 : ℝ) / 80000000000)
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
    have hc' : ((444132549521 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G0Lo, G0Hi, G64Lo, G64Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- **The whole tree**: `0 < f263` on the cell root box
(66 pass leaves + 65 glue, applied bottom-up). -/
theorem cell1_root  : ∀ x ∈ G0Box, 0 < f263 x :=
  glue0 (glue1 (glue2 (glue3 (glue4 (glue5 (P0leaf) (glue7 (P1leaf) (P2leaf))) (P3leaf)) (glue11 (P4leaf) (glue13 (P5leaf) (P6leaf)))) (glue16 (glue17 (glue18 (P7leaf) (glue20 (P8leaf) (P9leaf))) (glue23 (P10leaf) (glue25 (P11leaf) (P12leaf)))) (glue28 (glue29 (P13leaf) (P14leaf)) (glue32 (P15leaf) (P16leaf))))) (glue35 (glue36 (glue37 (glue38 (P17leaf) (P18leaf)) (glue41 (P19leaf) (glue43 (P20leaf) (P21leaf)))) (glue46 (P22leaf) (glue48 (P23leaf) (P24leaf)))) (glue51 (glue52 (P25leaf) (glue54 (P26leaf) (P27leaf))) (glue57 (glue58 (P28leaf) (P29leaf)) (glue61 (P30leaf) (P31leaf)))))) (glue64 (glue65 (glue66 (glue67 (glue68 (P32leaf) (P33leaf)) (glue71 (P34leaf) (glue73 (P35leaf) (P36leaf)))) (glue76 (glue77 (P37leaf) (P38leaf)) (glue80 (P39leaf) (P40leaf)))) (glue83 (glue84 (glue85 (P41leaf) (P42leaf)) (glue88 (P43leaf) (P44leaf))) (glue91 (glue92 (P45leaf) (P46leaf)) (glue95 (P47leaf) (P48leaf))))) (glue98 (glue99 (glue100 (glue101 (P49leaf) (P50leaf)) (glue104 (P51leaf) (glue106 (P52leaf) (P53leaf)))) (glue109 (glue110 (P54leaf) (P55leaf)) (glue113 (P56leaf) (P57leaf)))) (glue116 (glue117 (glue118 (P58leaf) (P59leaf)) (glue121 (P60leaf) (P61leaf))) (glue124 (glue125 (P62leaf) (P63leaf)) (glue128 (P64leaf) (P65leaf))))))

#print axioms cell1_root

/-- **The tree in the bank-reduction `hcell` shape** (the same literals). -/
theorem cell1_hcell  : ∀ x : Fin 3 → ℝ,
    x 0 ∈ Set.Icc (((147824588023 : ℝ) / 32000000000)) (((485510066029 : ℝ) / 80000000000)) ∧
    x 1 ∈ Set.Icc (((402755033013 : ℝ) / 80000000000)) (((485510066029 : ℝ) / 80000000000)) ∧
    x 2 ∈ Set.Icc ((4 : ℝ)) (((1611020132059 : ℝ) / 320000000000)) →
    0 < f263 x := by
  intro x hx
  refine cell1_root  x ?_
  intro k
  fin_cases k
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2

#print axioms cell1_hcell


end Wt0Sib.C1
end Kepler.Text.TaylorSecond
