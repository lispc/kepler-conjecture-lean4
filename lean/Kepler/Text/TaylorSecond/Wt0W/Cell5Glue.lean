/-
wt0 sibling-cell glue (prep-QZECFIC wt0,5) — lane `wt0-cells7-r1-w1`.

Each glue node is one 1-D split of the reconstructed bisection tree: the
parent box is the union of the two children boxes, so the parent's
`f263`-positivity follows from the children's.  No arithmetic.
-/
import Kepler.Text.TaylorSecond.Wt0W.Cell5Passes1
import Kepler.Text.TaylorSecond.Wt0W.Cell5Passes2
import Kepler.Text.TaylorSecond.Wt0W.Cell5Passes3
import Kepler.Text.TaylorSecond.Wt0W.Cell5Passes4
import Kepler.Text.TaylorSecond.Wt0W.Cell5Passes5

namespace Kepler.Text.TaylorSecond
namespace Wt0Sib.C5

open Kepler.Text
open HOL2
open Wt0Jet
open NLI2
open Wt0GI
open Wt0GILeaf
open Wt0Cell

set_option autoImplicit false


/-- glue `6` (axis x6): box of `7` ∪ box of `8`. -/
noncomputable def G6Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G6Hi : Fin 3 → ℝ := ![((20725145607 : ℝ) / 4000000000), ((528551006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000)]
def G6Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G6Lo k) (G6Hi k)}

theorem glue6
    (h1 : ∀ x ∈ P0Box, 0 < f263 x)
    (h2 : ∀ x ∈ P1Box, 0 < f263 x) :
    ∀ x ∈ G6Box, 0 < f263 x := by
  intro x hx
  simp only [G6Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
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
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G6Lo, G6Hi, P1LoR, P1HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `9` (axis x6): box of `10` ∪ box of `11`. -/
noncomputable def G9Lo : Fin 3 → ℝ := ![((20725145607 : ℝ) / 4000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G9Hi : Fin 3 → ℝ := ![((424646791267 : ℝ) / 80000000000), ((528551006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000)]
def G9Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G9Lo k) (G9Hi k)}

theorem glue9
    (h1 : ∀ x ∈ P2Box, 0 < f263 x)
    (h2 : ∀ x ∈ P3Box, 0 < f263 x) :
    ∀ x ∈ G9Box, 0 < f263 x := by
  intro x hx
  simp only [G9Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G9Lo, G9Hi, P2LoR, P2HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G9Lo, G9Hi, P3LoR, P3HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `5` (axis x4): box of `6` ∪ box of `9`. -/
noncomputable def G5Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G5Hi : Fin 3 → ℝ := ![((424646791267 : ℝ) / 80000000000), ((528551006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000)]
def G5Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G5Lo k) (G5Hi k)}

theorem glue5
    (h1 : ∀ x ∈ G6Box, 0 < f263 x)
    (h2 : ∀ x ∈ G9Box, 0 < f263 x) :
    ∀ x ∈ G5Box, 0 < f263 x := by
  intro x hx
  simp only [G5Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((20725145607 : ℝ) / 4000000000)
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
    have hc' : ((20725145607 : ℝ) / 4000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G5Lo, G5Hi, G9Lo, G9Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `4` (axis x5): box of `5` ∪ box of `12`. -/
noncomputable def G4Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G4Hi : Fin 3 → ℝ := ![((424646791267 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
def G4Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G4Lo k) (G4Hi k)}

theorem glue4
    (h1 : ∀ x ∈ G5Box, 0 < f263 x)
    (h2 : ∀ x ∈ P4Box, 0 < f263 x) :
    ∀ x ∈ G4Box, 0 < f263 x := by
  intro x hx
  simp only [G4Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((528551006603 : ℝ) / 128000000000)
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
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G4Lo, G4Hi, P4LoR, P4HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `14` (axis x5): box of `15` ∪ box of `16`. -/
noncomputable def G14Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G14Hi : Fin 3 → ℝ := ![((424646791267 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((2891020132059 : ℝ) / 640000000000)]
def G14Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G14Lo k) (G14Hi k)}

theorem glue14
    (h1 : ∀ x ∈ P5Box, 0 < f263 x)
    (h2 : ∀ x ∈ P6Box, 0 < f263 x) :
    ∀ x ∈ G14Box, 0 < f263 x := by
  intro x hx
  simp only [G14Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((528551006603 : ℝ) / 128000000000)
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
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G14Lo, G14Hi, P6LoR, P6HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `17` (axis x6): box of `18` ∪ box of `19`. -/
noncomputable def G17Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), (4 : ℝ), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G17Hi : Fin 3 → ℝ := ![((424646791267 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000)]
def G17Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G17Lo k) (G17Hi k)}

theorem glue17
    (h1 : ∀ x ∈ P7Box, 0 < f263 x)
    (h2 : ∀ x ∈ P8Box, 0 < f263 x) :
    ∀ x ∈ G17Box, 0 < f263 x := by
  intro x hx
  simp only [G17Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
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
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G17Lo, G17Hi, P8LoR, P8HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `13` (axis x6): box of `14` ∪ box of `17`. -/
noncomputable def G13Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G13Hi : Fin 3 → ℝ := ![((424646791267 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000)]
def G13Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G13Lo k) (G13Hi k)}

theorem glue13
    (h1 : ∀ x ∈ G14Box, 0 < f263 x)
    (h2 : ∀ x ∈ G17Box, 0 < f263 x) :
    ∀ x ∈ G13Box, 0 < f263 x := by
  intro x hx
  simp only [G13Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G13Lo, G13Hi, G17Lo, G17Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `3` (axis x6): box of `4` ∪ box of `13`. -/
noncomputable def G3Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G3Hi : Fin 3 → ℝ := ![((424646791267 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000)]
def G3Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G3Lo k) (G3Hi k)}

theorem glue3
    (h1 : ∀ x ∈ G4Box, 0 < f263 x)
    (h2 : ∀ x ∈ G13Box, 0 < f263 x) :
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
      simp only [G3Lo, G3Hi, G13Lo, G13Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `23` (axis x4): box of `24` ∪ box of `25`. -/
noncomputable def G23Lo : Fin 3 → ℝ := ![((424646791267 : ℝ) / 80000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G23Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((528551006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
def G23Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G23Lo k) (G23Hi k)}

theorem glue23
    (h1 : ∀ x ∈ P9Box, 0 < f263 x)
    (h2 : ∀ x ∈ P10Box, 0 < f263 x) :
    ∀ x ∈ G23Box, 0 < f263 x := by
  intro x hx
  simp only [G23Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((217395335197 : ℝ) / 40000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G23Lo, G23Hi, P9LoR, P9HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((217395335197 : ℝ) / 40000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G23Lo, G23Hi, P10LoR, P10HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `22` (axis x6): box of `23` ∪ box of `26`. -/
noncomputable def G22Lo : Fin 3 → ℝ := ![((424646791267 : ℝ) / 80000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G22Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((528551006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000)]
def G22Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G22Lo k) (G22Hi k)}

theorem glue22
    (h1 : ∀ x ∈ G23Box, 0 < f263 x)
    (h2 : ∀ x ∈ P11Box, 0 < f263 x) :
    ∀ x ∈ G22Box, 0 < f263 x := by
  intro x hx
  simp only [G22Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G22Lo, G22Hi, G23Lo, G23Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G22Lo, G22Hi, P11LoR, P11HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `27` (axis x6): box of `28` ∪ box of `29`. -/
noncomputable def G27Lo : Fin 3 → ℝ := ![((424646791267 : ℝ) / 80000000000), ((528551006603 : ℝ) / 128000000000), (4 : ℝ)]
noncomputable def G27Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
def G27Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G27Lo k) (G27Hi k)}

theorem glue27
    (h1 : ∀ x ∈ P12Box, 0 < f263 x)
    (h2 : ∀ x ∈ P13Box, 0 < f263 x) :
    ∀ x ∈ G27Box, 0 < f263 x := by
  intro x hx
  simp only [G27Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G27Lo, G27Hi, P12LoR, P12HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G27Lo, G27Hi, P13LoR, P13HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `21` (axis x5): box of `22` ∪ box of `27`. -/
noncomputable def G21Lo : Fin 3 → ℝ := ![((424646791267 : ℝ) / 80000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G21Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
def G21Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G21Lo k) (G21Hi k)}

theorem glue21
    (h1 : ∀ x ∈ G22Box, 0 < f263 x)
    (h2 : ∀ x ∈ G27Box, 0 < f263 x) :
    ∀ x ∈ G21Box, 0 < f263 x := by
  intro x hx
  simp only [G21Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((528551006603 : ℝ) / 128000000000)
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
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G21Lo, G21Hi, G27Lo, G27Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `31` (axis x5): box of `32` ∪ box of `33`. -/
noncomputable def G31Lo : Fin 3 → ℝ := ![((424646791267 : ℝ) / 80000000000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G31Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((2891020132059 : ℝ) / 640000000000)]
def G31Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G31Lo k) (G31Hi k)}

theorem glue31
    (h1 : ∀ x ∈ P14Box, 0 < f263 x)
    (h2 : ∀ x ∈ P15Box, 0 < f263 x) :
    ∀ x ∈ G31Box, 0 < f263 x := by
  intro x hx
  simp only [G31Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G31Lo, G31Hi, P14LoR, P14HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G31Lo, G31Hi, P15LoR, P15HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `34` (axis x6): box of `35` ∪ box of `36`. -/
noncomputable def G34Lo : Fin 3 → ℝ := ![((424646791267 : ℝ) / 80000000000), (4 : ℝ), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G34Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000)]
def G34Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G34Lo k) (G34Hi k)}

theorem glue34
    (h1 : ∀ x ∈ P16Box, 0 < f263 x)
    (h2 : ∀ x ∈ P17Box, 0 < f263 x) :
    ∀ x ∈ G34Box, 0 < f263 x := by
  intro x hx
  simp only [G34Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G34Lo, G34Hi, P16LoR, P16HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G34Lo, G34Hi, P17LoR, P17HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `30` (axis x6): box of `31` ∪ box of `34`. -/
noncomputable def G30Lo : Fin 3 → ℝ := ![((424646791267 : ℝ) / 80000000000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G30Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000)]
def G30Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G30Lo k) (G30Hi k)}

theorem glue30
    (h1 : ∀ x ∈ G31Box, 0 < f263 x)
    (h2 : ∀ x ∈ G34Box, 0 < f263 x) :
    ∀ x ∈ G30Box, 0 < f263 x := by
  intro x hx
  simp only [G30Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G30Lo, G30Hi, G31Lo, G31Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G30Lo, G30Hi, G34Lo, G34Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `20` (axis x6): box of `21` ∪ box of `30`. -/
noncomputable def G20Lo : Fin 3 → ℝ := ![((424646791267 : ℝ) / 80000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G20Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000)]
def G20Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G20Lo k) (G20Hi k)}

theorem glue20
    (h1 : ∀ x ∈ G21Box, 0 < f263 x)
    (h2 : ∀ x ∈ G30Box, 0 < f263 x) :
    ∀ x ∈ G20Box, 0 < f263 x := by
  intro x hx
  simp only [G20Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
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
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G20Lo, G20Hi, G30Lo, G30Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `2` (axis x4): box of `3` ∪ box of `20`. -/
noncomputable def G2Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G2Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000)]
def G2Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G2Lo k) (G2Hi k)}

theorem glue2
    (h1 : ∀ x ∈ G3Box, 0 < f263 x)
    (h2 : ∀ x ∈ G20Box, 0 < f263 x) :
    ∀ x ∈ G2Box, 0 < f263 x := by
  intro x hx
  simp only [G2Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((424646791267 : ℝ) / 80000000000)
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
    have hc' : ((424646791267 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G2Lo, G2Hi, G20Lo, G20Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `40` (axis x5): box of `41` ∪ box of `42`. -/
noncomputable def G40Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), (4 : ℝ)]
noncomputable def G40Hi : Fin 3 → ℝ := ![((424646791267 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
def G40Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G40Lo k) (G40Hi k)}

theorem glue40
    (h1 : ∀ x ∈ P18Box, 0 < f263 x)
    (h2 : ∀ x ∈ P19Box, 0 < f263 x) :
    ∀ x ∈ G40Box, 0 < f263 x := by
  intro x hx
  simp only [G40Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((561653019809 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G40Lo, G40Hi, P18LoR, P18HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((561653019809 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G40Lo, G40Hi, P19LoR, P19HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `43` (axis x5): box of `44` ∪ box of `45`. -/
noncomputable def G43Lo : Fin 3 → ℝ := ![((424646791267 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), (4 : ℝ)]
noncomputable def G43Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
def G43Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G43Lo k) (G43Hi k)}

theorem glue43
    (h1 : ∀ x ∈ P20Box, 0 < f263 x)
    (h2 : ∀ x ∈ P21Box, 0 < f263 x) :
    ∀ x ∈ G43Box, 0 < f263 x := by
  intro x hx
  simp only [G43Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((561653019809 : ℝ) / 128000000000)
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
    have hc' : ((561653019809 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G43Lo, G43Hi, P21LoR, P21HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `39` (axis x4): box of `40` ∪ box of `43`. -/
noncomputable def G39Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), (4 : ℝ)]
noncomputable def G39Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
def G39Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G39Lo k) (G39Hi k)}

theorem glue39
    (h1 : ∀ x ∈ G40Box, 0 < f263 x)
    (h2 : ∀ x ∈ G43Box, 0 < f263 x) :
    ∀ x ∈ G39Box, 0 < f263 x := by
  intro x hx
  simp only [G39Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((424646791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G39Lo, G39Hi, G40Lo, G40Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((424646791267 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G39Lo, G39Hi, G43Lo, G43Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `47` (axis x4): box of `48` ∪ box of `49`. -/
noncomputable def G47Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G47Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000)]
def G47Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G47Lo k) (G47Hi k)}

theorem glue47
    (h1 : ∀ x ∈ P22Box, 0 < f263 x)
    (h2 : ∀ x ∈ P23Box, 0 < f263 x) :
    ∀ x ∈ G47Box, 0 < f263 x := by
  intro x hx
  simp only [G47Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((424646791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G47Lo, G47Hi, P22LoR, P22HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((424646791267 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G47Lo, G47Hi, P23LoR, P23HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `51` (axis x4): box of `52` ∪ box of `53`. -/
noncomputable def G51Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G51Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((3056530198089 : ℝ) / 640000000000)]
def G51Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G51Lo k) (G51Hi k)}

theorem glue51
    (h1 : ∀ x ∈ P24Box, 0 < f263 x)
    (h2 : ∀ x ∈ P25Box, 0 < f263 x) :
    ∀ x ∈ G51Box, 0 < f263 x := by
  intro x hx
  simp only [G51Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((424646791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G51Lo, G51Hi, P24LoR, P24HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((424646791267 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G51Lo, G51Hi, P25LoR, P25HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `50` (axis x6): box of `51` ∪ box of `54`. -/
noncomputable def G50Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G50Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G50Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G50Lo k) (G50Hi k)}

theorem glue50
    (h1 : ∀ x ∈ G51Box, 0 < f263 x)
    (h2 : ∀ x ∈ P26Box, 0 < f263 x) :
    ∀ x ∈ G50Box, 0 < f263 x := by
  intro x hx
  simp only [G50Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G50Lo, G50Hi, G51Lo, G51Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G50Lo, G50Hi, P26LoR, P26HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `46` (axis x6): box of `47` ∪ box of `50`. -/
noncomputable def G46Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G46Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G46Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G46Lo k) (G46Hi k)}

theorem glue46
    (h1 : ∀ x ∈ G47Box, 0 < f263 x)
    (h2 : ∀ x ∈ G50Box, 0 < f263 x) :
    ∀ x ∈ G46Box, 0 < f263 x := by
  intro x hx
  simp only [G46Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G46Lo, G46Hi, G50Lo, G50Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `38` (axis x6): box of `39` ∪ box of `46`. -/
noncomputable def G38Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), (4 : ℝ)]
noncomputable def G38Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G38Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G38Lo k) (G38Hi k)}

theorem glue38
    (h1 : ∀ x ∈ G39Box, 0 < f263 x)
    (h2 : ∀ x ∈ G46Box, 0 < f263 x) :
    ∀ x ∈ G38Box, 0 < f263 x := by
  intro x hx
  simp only [G38Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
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
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G38Lo, G38Hi, G46Lo, G46Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `57` (axis x4): box of `58` ∪ box of `59`. -/
noncomputable def G57Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G57Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
def G57Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G57Lo k) (G57Hi k)}

theorem glue57
    (h1 : ∀ x ∈ P27Box, 0 < f263 x)
    (h2 : ∀ x ∈ P28Box, 0 < f263 x) :
    ∀ x ∈ G57Box, 0 < f263 x := by
  intro x hx
  simp only [G57Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((424646791267 : ℝ) / 80000000000)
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
    have hc' : ((424646791267 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G57Lo, G57Hi, P28LoR, P28HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `61` (axis x4): box of `62` ∪ box of `63`. -/
noncomputable def G61Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G61Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000)]
def G61Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G61Lo k) (G61Hi k)}

theorem glue61
    (h1 : ∀ x ∈ P29Box, 0 < f263 x)
    (h2 : ∀ x ∈ P30Box, 0 < f263 x) :
    ∀ x ∈ G61Box, 0 < f263 x := by
  intro x hx
  simp only [G61Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((424646791267 : ℝ) / 80000000000)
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
    have hc' : ((424646791267 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G61Lo, G61Hi, P30LoR, P30HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `64` (axis x6): box of `65` ∪ box of `66`. -/
noncomputable def G64Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G64Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G64Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G64Lo k) (G64Hi k)}

theorem glue64
    (h1 : ∀ x ∈ P31Box, 0 < f263 x)
    (h2 : ∀ x ∈ P32Box, 0 < f263 x) :
    ∀ x ∈ G64Box, 0 < f263 x := by
  intro x hx
  simp only [G64Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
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
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G64Lo, G64Hi, P32LoR, P32HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `60` (axis x6): box of `61` ∪ box of `64`. -/
noncomputable def G60Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G60Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G60Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G60Lo k) (G60Hi k)}

theorem glue60
    (h1 : ∀ x ∈ G61Box, 0 < f263 x)
    (h2 : ∀ x ∈ G64Box, 0 < f263 x) :
    ∀ x ∈ G60Box, 0 < f263 x := by
  intro x hx
  simp only [G60Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G60Lo, G60Hi, G64Lo, G64Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `56` (axis x6): box of `57` ∪ box of `60`. -/
noncomputable def G56Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G56Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G56Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G56Lo k) (G56Hi k)}

theorem glue56
    (h1 : ∀ x ∈ G57Box, 0 < f263 x)
    (h2 : ∀ x ∈ G60Box, 0 < f263 x) :
    ∀ x ∈ G56Box, 0 < f263 x := by
  intro x hx
  simp only [G56Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G56Lo, G56Hi, G57Lo, G57Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G56Lo, G56Hi, G60Lo, G60Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `68` (axis x4): box of `69` ∪ box of `70`. -/
noncomputable def G68Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G68Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((272551006603 : ℝ) / 64000000000)]
def G68Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G68Lo k) (G68Hi k)}

theorem glue68
    (h1 : ∀ x ∈ P33Box, 0 < f263 x)
    (h2 : ∀ x ∈ P34Box, 0 < f263 x) :
    ∀ x ∈ G68Box, 0 < f263 x := by
  intro x hx
  simp only [G68Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((424646791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G68Lo, G68Hi, P33LoR, P33HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((424646791267 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G68Lo, G68Hi, P34LoR, P34HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `73` (axis x6): box of `74` ∪ box of `75`. -/
noncomputable def G73Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G73Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G73Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G73Lo k) (G73Hi k)}

theorem glue73
    (h1 : ∀ x ∈ P36Box, 0 < f263 x)
    (h2 : ∀ x ∈ P37Box, 0 < f263 x) :
    ∀ x ∈ G73Box, 0 < f263 x := by
  intro x hx
  simp only [G73Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G73Lo, G73Hi, P36LoR, P36HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G73Lo, G73Hi, P37LoR, P37HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `71` (axis x6): box of `72` ∪ box of `73`. -/
noncomputable def G71Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G71Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G71Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G71Lo k) (G71Hi k)}

theorem glue71
    (h1 : ∀ x ∈ P35Box, 0 < f263 x)
    (h2 : ∀ x ∈ G73Box, 0 < f263 x) :
    ∀ x ∈ G71Box, 0 < f263 x := by
  intro x hx
  simp only [G71Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G71Lo, G71Hi, P35LoR, P35HiR,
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
noncomputable def G67Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G67Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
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


/-- glue `55` (axis x5): box of `56` ∪ box of `67`. -/
noncomputable def G55Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G55Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G55Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G55Lo k) (G55Hi k)}

theorem glue55
    (h1 : ∀ x ∈ G56Box, 0 < f263 x)
    (h2 : ∀ x ∈ G67Box, 0 < f263 x) :
    ∀ x ∈ G55Box, 0 < f263 x := by
  intro x hx
  simp only [G55Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G55Lo, G55Hi, G56Lo, G56Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G55Lo, G55Hi, G67Lo, G67Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `37` (axis x5): box of `38` ∪ box of `55`. -/
noncomputable def G37Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), (4 : ℝ)]
noncomputable def G37Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G37Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G37Lo k) (G37Hi k)}

theorem glue37
    (h1 : ∀ x ∈ G38Box, 0 < f263 x)
    (h2 : ∀ x ∈ G55Box, 0 < f263 x) :
    ∀ x ∈ G37Box, 0 < f263 x := by
  intro x hx
  simp only [G37Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G37Lo, G37Hi, G55Lo, G55Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `1` (axis x5): box of `2` ∪ box of `37`. -/
noncomputable def G1Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G1Hi : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G1Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G1Lo k) (G1Hi k)}

theorem glue1
    (h1 : ∀ x ∈ G2Box, 0 < f263 x)
    (h2 : ∀ x ∈ G37Box, 0 < f263 x) :
    ∀ x ∈ G1Box, 0 < f263 x := by
  intro x hx
  simp only [G1Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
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
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G1Lo, G1Hi, G37Lo, G37Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `81` (axis x4): box of `82` ∪ box of `83`. -/
noncomputable def G81Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G81Hi : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), ((528551006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
def G81Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G81Lo k) (G81Hi k)}

theorem glue81
    (h1 : ∀ x ∈ P38Box, 0 < f263 x)
    (h2 : ∀ x ∈ P39Box, 0 < f263 x) :
    ∀ x ∈ G81Box, 0 < f263 x := by
  intro x hx
  simp only [G81Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((56884803581 : ℝ) / 10000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G81Lo, G81Hi, P38LoR, P38HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((56884803581 : ℝ) / 10000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G81Lo, G81Hi, P39LoR, P39HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `80` (axis x6): box of `81` ∪ box of `84`. -/
noncomputable def G80Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G80Hi : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), ((528551006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000)]
def G80Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G80Lo k) (G80Hi k)}

theorem glue80
    (h1 : ∀ x ∈ G81Box, 0 < f263 x)
    (h2 : ∀ x ∈ P40Box, 0 < f263 x) :
    ∀ x ∈ G80Box, 0 < f263 x := by
  intro x hx
  simp only [G80Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G80Lo, G80Hi, G81Lo, G81Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G80Lo, G80Hi, P40LoR, P40HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `85` (axis x6): box of `86` ∪ box of `87`. -/
noncomputable def G85Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((528551006603 : ℝ) / 128000000000), (4 : ℝ)]
noncomputable def G85Hi : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
def G85Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G85Lo k) (G85Hi k)}

theorem glue85
    (h1 : ∀ x ∈ P41Box, 0 < f263 x)
    (h2 : ∀ x ∈ P42Box, 0 < f263 x) :
    ∀ x ∈ G85Box, 0 < f263 x := by
  intro x hx
  simp only [G85Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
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
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G85Lo, G85Hi, P42LoR, P42HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `79` (axis x5): box of `80` ∪ box of `85`. -/
noncomputable def G79Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G79Hi : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
def G79Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G79Lo k) (G79Hi k)}

theorem glue79
    (h1 : ∀ x ∈ G80Box, 0 < f263 x)
    (h2 : ∀ x ∈ G85Box, 0 < f263 x) :
    ∀ x ∈ G79Box, 0 < f263 x := by
  intro x hx
  simp only [G79Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G79Lo, G79Hi, G80Lo, G80Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G79Lo, G79Hi, G85Lo, G85Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `90` (axis x4): box of `91` ∪ box of `92`. -/
noncomputable def G90Lo : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G90Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((528551006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
def G90Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G90Lo k) (G90Hi k)}

theorem glue90
    (h1 : ∀ x ∈ P43Box, 0 < f263 x)
    (h2 : ∀ x ∈ P44Box, 0 < f263 x) :
    ∀ x ∈ G90Box, 0 < f263 x := by
  intro x hx
  simp only [G90Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((237683093451 : ℝ) / 40000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G90Lo, G90Hi, P43LoR, P43HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((237683093451 : ℝ) / 40000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G90Lo, G90Hi, P44LoR, P44HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `89` (axis x6): box of `90` ∪ box of `93`. -/
noncomputable def G89Lo : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G89Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((528551006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000)]
def G89Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G89Lo k) (G89Hi k)}

theorem glue89
    (h1 : ∀ x ∈ G90Box, 0 < f263 x)
    (h2 : ∀ x ∈ P45Box, 0 < f263 x) :
    ∀ x ∈ G89Box, 0 < f263 x := by
  intro x hx
  simp only [G89Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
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
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G89Lo, G89Hi, P45LoR, P45HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `94` (axis x6): box of `95` ∪ box of `96`. -/
noncomputable def G94Lo : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), ((528551006603 : ℝ) / 128000000000), (4 : ℝ)]
noncomputable def G94Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
def G94Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G94Lo k) (G94Hi k)}

theorem glue94
    (h1 : ∀ x ∈ P46Box, 0 < f263 x)
    (h2 : ∀ x ∈ P47Box, 0 < f263 x) :
    ∀ x ∈ G94Box, 0 < f263 x := by
  intro x hx
  simp only [G94Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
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
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G94Lo, G94Hi, P47LoR, P47HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `88` (axis x5): box of `89` ∪ box of `94`. -/
noncomputable def G88Lo : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G88Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
def G88Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G88Lo k) (G88Hi k)}

theorem glue88
    (h1 : ∀ x ∈ G89Box, 0 < f263 x)
    (h2 : ∀ x ∈ G94Box, 0 < f263 x) :
    ∀ x ∈ G88Box, 0 < f263 x := by
  intro x hx
  simp only [G88Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((528551006603 : ℝ) / 128000000000)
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
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G88Lo, G88Hi, G94Lo, G94Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `78` (axis x4): box of `79` ∪ box of `88`. -/
noncomputable def G78Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G78Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
def G78Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G78Lo k) (G78Hi k)}

theorem glue78
    (h1 : ∀ x ∈ G79Box, 0 < f263 x)
    (h2 : ∀ x ∈ G88Box, 0 < f263 x) :
    ∀ x ∈ G78Box, 0 < f263 x := by
  intro x hx
  simp only [G78Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((18608892311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G78Lo, G78Hi, G79Lo, G79Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18608892311 : ℝ) / 3200000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G78Lo, G78Hi, G88Lo, G88Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `99` (axis x5): box of `100` ∪ box of `101`. -/
noncomputable def G99Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G99Hi : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), ((272551006603 : ℝ) / 64000000000), ((2891020132059 : ℝ) / 640000000000)]
def G99Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G99Lo k) (G99Hi k)}

theorem glue99
    (h1 : ∀ x ∈ P48Box, 0 < f263 x)
    (h2 : ∀ x ∈ P49Box, 0 < f263 x) :
    ∀ x ∈ G99Box, 0 < f263 x := by
  intro x hx
  simp only [G99Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G99Lo, G99Hi, P48LoR, P48HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G99Lo, G99Hi, P49LoR, P49HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `103` (axis x6): box of `104` ∪ box of `105`. -/
noncomputable def G103Lo : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G103Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((528551006603 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000)]
def G103Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G103Lo k) (G103Hi k)}

theorem glue103
    (h1 : ∀ x ∈ P50Box, 0 < f263 x)
    (h2 : ∀ x ∈ P51Box, 0 < f263 x) :
    ∀ x ∈ G103Box, 0 < f263 x := by
  intro x hx
  simp only [G103Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((561653019809 : ℝ) / 128000000000)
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
    have hc' : ((561653019809 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G103Lo, G103Hi, P51LoR, P51HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `102` (axis x5): box of `103` ∪ box of `106`. -/
noncomputable def G102Lo : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G102Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((2891020132059 : ℝ) / 640000000000)]
def G102Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G102Lo k) (G102Hi k)}

theorem glue102
    (h1 : ∀ x ∈ G103Box, 0 < f263 x)
    (h2 : ∀ x ∈ P52Box, 0 < f263 x) :
    ∀ x ∈ G102Box, 0 < f263 x := by
  intro x hx
  simp only [G102Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((528551006603 : ℝ) / 128000000000)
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
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G102Lo, G102Hi, P52LoR, P52HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `98` (axis x4): box of `99` ∪ box of `102`. -/
noncomputable def G98Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G98Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((2891020132059 : ℝ) / 640000000000)]
def G98Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G98Lo k) (G98Hi k)}

theorem glue98
    (h1 : ∀ x ∈ G99Box, 0 < f263 x)
    (h2 : ∀ x ∈ G102Box, 0 < f263 x) :
    ∀ x ∈ G98Box, 0 < f263 x := by
  intro x hx
  simp only [G98Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((18608892311 : ℝ) / 3200000000)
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
    have hc' : ((18608892311 : ℝ) / 3200000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G98Lo, G98Hi, G102Lo, G102Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `108` (axis x6): box of `109` ∪ box of `110`. -/
noncomputable def G108Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), (4 : ℝ), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G108Hi : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), ((272551006603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000)]
def G108Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G108Lo k) (G108Hi k)}

theorem glue108
    (h1 : ∀ x ∈ P53Box, 0 < f263 x)
    (h2 : ∀ x ∈ P54Box, 0 < f263 x) :
    ∀ x ∈ G108Box, 0 < f263 x := by
  intro x hx
  simp only [G108Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G108Lo, G108Hi, P53LoR, P53HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G108Lo, G108Hi, P54LoR, P54HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `112` (axis x5): box of `113` ∪ box of `114`. -/
noncomputable def G112Lo : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), (4 : ℝ), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G112Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((3056530198089 : ℝ) / 640000000000)]
def G112Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G112Lo k) (G112Hi k)}

theorem glue112
    (h1 : ∀ x ∈ P55Box, 0 < f263 x)
    (h2 : ∀ x ∈ P56Box, 0 < f263 x) :
    ∀ x ∈ G112Box, 0 < f263 x := by
  intro x hx
  simp only [G112Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((528551006603 : ℝ) / 128000000000)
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
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G112Lo, G112Hi, P56LoR, P56HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `111` (axis x6): box of `112` ∪ box of `115`. -/
noncomputable def G111Lo : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), (4 : ℝ), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G111Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000)]
def G111Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G111Lo k) (G111Hi k)}

theorem glue111
    (h1 : ∀ x ∈ G112Box, 0 < f263 x)
    (h2 : ∀ x ∈ P57Box, 0 < f263 x) :
    ∀ x ∈ G111Box, 0 < f263 x := by
  intro x hx
  simp only [G111Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G111Lo, G111Hi, G112Lo, G112Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G111Lo, G111Hi, P57LoR, P57HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `107` (axis x4): box of `108` ∪ box of `111`. -/
noncomputable def G107Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), (4 : ℝ), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G107Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000)]
def G107Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G107Lo k) (G107Hi k)}

theorem glue107
    (h1 : ∀ x ∈ G108Box, 0 < f263 x)
    (h2 : ∀ x ∈ G111Box, 0 < f263 x) :
    ∀ x ∈ G107Box, 0 < f263 x := by
  intro x hx
  simp only [G107Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((18608892311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G107Lo, G107Hi, G108Lo, G108Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18608892311 : ℝ) / 3200000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G107Lo, G107Hi, G111Lo, G111Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `97` (axis x6): box of `98` ∪ box of `107`. -/
noncomputable def G97Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G97Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000)]
def G97Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G97Lo k) (G97Hi k)}

theorem glue97
    (h1 : ∀ x ∈ G98Box, 0 < f263 x)
    (h2 : ∀ x ∈ G107Box, 0 < f263 x) :
    ∀ x ∈ G97Box, 0 < f263 x := by
  intro x hx
  simp only [G97Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G97Lo, G97Hi, G107Lo, G107Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `77` (axis x6): box of `78` ∪ box of `97`. -/
noncomputable def G77Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G77Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000)]
def G77Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G77Lo k) (G77Hi k)}

theorem glue77
    (h1 : ∀ x ∈ G78Box, 0 < f263 x)
    (h2 : ∀ x ∈ G97Box, 0 < f263 x) :
    ∀ x ∈ G77Box, 0 < f263 x := by
  intro x hx
  simp only [G77Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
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
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G77Lo, G77Hi, G97Lo, G97Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `119` (axis x5): box of `120` ∪ box of `121`. -/
noncomputable def G119Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), (4 : ℝ)]
noncomputable def G119Hi : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), ((2891020132059 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
def G119Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G119Lo k) (G119Hi k)}

theorem glue119
    (h1 : ∀ x ∈ P58Box, 0 < f263 x)
    (h2 : ∀ x ∈ P59Box, 0 < f263 x) :
    ∀ x ∈ G119Box, 0 < f263 x := by
  intro x hx
  simp only [G119Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((561653019809 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G119Lo, G119Hi, P58LoR, P58HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((561653019809 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G119Lo, G119Hi, P59LoR, P59HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `124` (axis x6): box of `125` ∪ box of `126`. -/
noncomputable def G124Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G124Hi : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), ((2891020132059 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G124Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G124Lo k) (G124Hi k)}

theorem glue124
    (h1 : ∀ x ∈ P61Box, 0 < f263 x)
    (h2 : ∀ x ∈ P62Box, 0 < f263 x) :
    ∀ x ∈ G124Box, 0 < f263 x := by
  intro x hx
  simp only [G124Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G124Lo, G124Hi, P61LoR, P61HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G124Lo, G124Hi, P62LoR, P62HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `122` (axis x6): box of `123` ∪ box of `124`. -/
noncomputable def G122Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G122Hi : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), ((2891020132059 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G122Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G122Lo k) (G122Hi k)}

theorem glue122
    (h1 : ∀ x ∈ P60Box, 0 < f263 x)
    (h2 : ∀ x ∈ G124Box, 0 < f263 x) :
    ∀ x ∈ G122Box, 0 < f263 x := by
  intro x hx
  simp only [G122Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G122Lo, G122Hi, P60LoR, P60HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G122Lo, G122Hi, G124Lo, G124Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `118` (axis x6): box of `119` ∪ box of `122`. -/
noncomputable def G118Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), (4 : ℝ)]
noncomputable def G118Hi : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), ((2891020132059 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G118Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G118Lo k) (G118Hi k)}

theorem glue118
    (h1 : ∀ x ∈ G119Box, 0 < f263 x)
    (h2 : ∀ x ∈ G122Box, 0 < f263 x) :
    ∀ x ∈ G118Box, 0 < f263 x := by
  intro x hx
  simp only [G118Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G118Lo, G118Hi, G119Lo, G119Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G118Lo, G118Hi, G122Lo, G122Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `129` (axis x6): box of `130` ∪ box of `131`. -/
noncomputable def G129Lo : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), ((272551006603 : ℝ) / 64000000000), (4 : ℝ)]
noncomputable def G129Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((561653019809 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000)]
def G129Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G129Lo k) (G129Hi k)}

theorem glue129
    (h1 : ∀ x ∈ P63Box, 0 < f263 x)
    (h2 : ∀ x ∈ P64Box, 0 < f263 x) :
    ∀ x ∈ G129Box, 0 < f263 x := by
  intro x hx
  simp only [G129Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G129Lo, G129Hi, P63LoR, P63HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G129Lo, G129Hi, P64LoR, P64HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `128` (axis x5): box of `129` ∪ box of `132`. -/
noncomputable def G128Lo : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), ((272551006603 : ℝ) / 64000000000), (4 : ℝ)]
noncomputable def G128Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
def G128Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G128Lo k) (G128Hi k)}

theorem glue128
    (h1 : ∀ x ∈ G129Box, 0 < f263 x)
    (h2 : ∀ x ∈ P65Box, 0 < f263 x) :
    ∀ x ∈ G128Box, 0 < f263 x := by
  intro x hx
  simp only [G128Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((561653019809 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G128Lo, G128Hi, G129Lo, G129Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((561653019809 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G128Lo, G128Hi, P65LoR, P65HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `134` (axis x5): box of `135` ∪ box of `136`. -/
noncomputable def G134Lo : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G134Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000)]
def G134Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G134Lo k) (G134Hi k)}

theorem glue134
    (h1 : ∀ x ∈ P66Box, 0 < f263 x)
    (h2 : ∀ x ∈ P67Box, 0 < f263 x) :
    ∀ x ∈ G134Box, 0 < f263 x := by
  intro x hx
  simp only [G134Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((561653019809 : ℝ) / 128000000000)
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
    have hc' : ((561653019809 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G134Lo, G134Hi, P67LoR, P67HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `137` (axis x6): box of `138` ∪ box of `139`. -/
noncomputable def G137Lo : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), ((272551006603 : ℝ) / 64000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G137Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G137Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G137Lo k) (G137Hi k)}

theorem glue137
    (h1 : ∀ x ∈ P68Box, 0 < f263 x)
    (h2 : ∀ x ∈ P69Box, 0 < f263 x) :
    ∀ x ∈ G137Box, 0 < f263 x := by
  intro x hx
  simp only [G137Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G137Lo, G137Hi, P68LoR, P68HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G137Lo, G137Hi, P69LoR, P69HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `133` (axis x6): box of `134` ∪ box of `137`. -/
noncomputable def G133Lo : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G133Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G133Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G133Lo k) (G133Hi k)}

theorem glue133
    (h1 : ∀ x ∈ G134Box, 0 < f263 x)
    (h2 : ∀ x ∈ G137Box, 0 < f263 x) :
    ∀ x ∈ G133Box, 0 < f263 x := by
  intro x hx
  simp only [G133Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G133Lo, G133Hi, G134Lo, G134Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G133Lo, G133Hi, G137Lo, G137Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `127` (axis x6): box of `128` ∪ box of `133`. -/
noncomputable def G127Lo : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), ((272551006603 : ℝ) / 64000000000), (4 : ℝ)]
noncomputable def G127Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G127Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G127Lo k) (G127Hi k)}

theorem glue127
    (h1 : ∀ x ∈ G128Box, 0 < f263 x)
    (h2 : ∀ x ∈ G133Box, 0 < f263 x) :
    ∀ x ∈ G127Box, 0 < f263 x := by
  intro x hx
  simp only [G127Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G127Lo, G127Hi, G128Lo, G128Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G127Lo, G127Hi, G133Lo, G133Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `117` (axis x4): box of `118` ∪ box of `127`. -/
noncomputable def G117Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), (4 : ℝ)]
noncomputable def G117Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G117Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G117Lo k) (G117Hi k)}

theorem glue117
    (h1 : ∀ x ∈ G118Box, 0 < f263 x)
    (h2 : ∀ x ∈ G127Box, 0 < f263 x) :
    ∀ x ∈ G117Box, 0 < f263 x := by
  intro x hx
  simp only [G117Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((18608892311 : ℝ) / 3200000000)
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
    have hc' : ((18608892311 : ℝ) / 3200000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G117Lo, G117Hi, G127Lo, G127Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `144` (axis x5): box of `145` ∪ box of `146`. -/
noncomputable def G144Lo : Fin 3 → ℝ := ![((18608892311 : ℝ) / 3200000000), ((2891020132059 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G144Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
def G144Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G144Lo k) (G144Hi k)}

theorem glue144
    (h1 : ∀ x ∈ P71Box, 0 < f263 x)
    (h2 : ∀ x ∈ P72Box, 0 < f263 x) :
    ∀ x ∈ G144Box, 0 < f263 x := by
  intro x hx
  simp only [G144Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((1486887582537 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G144Lo, G144Hi, P71LoR, P71HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1486887582537 : ℝ) / 320000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G144Lo, G144Hi, P72LoR, P72HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `142` (axis x4): box of `143` ∪ box of `144`. -/
noncomputable def G142Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G142Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
def G142Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G142Lo k) (G142Hi k)}

theorem glue142
    (h1 : ∀ x ∈ P70Box, 0 < f263 x)
    (h2 : ∀ x ∈ G144Box, 0 < f263 x) :
    ∀ x ∈ G142Box, 0 < f263 x := by
  intro x hx
  simp only [G142Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((18608892311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G142Lo, G142Hi, P70LoR, P70HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18608892311 : ℝ) / 3200000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G142Lo, G142Hi, G144Lo, G144Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `148` (axis x4): box of `149` ∪ box of `150`. -/
noncomputable def G148Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G148Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000)]
def G148Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G148Lo k) (G148Hi k)}

theorem glue148
    (h1 : ∀ x ∈ P73Box, 0 < f263 x)
    (h2 : ∀ x ∈ P74Box, 0 < f263 x) :
    ∀ x ∈ G148Box, 0 < f263 x := by
  intro x hx
  simp only [G148Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((18608892311 : ℝ) / 3200000000)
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
    have hc' : ((18608892311 : ℝ) / 3200000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G148Lo, G148Hi, P74LoR, P74HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `152` (axis x4): box of `153` ∪ box of `154`. -/
noncomputable def G152Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G152Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000), ((3056530198089 : ℝ) / 640000000000)]
def G152Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G152Lo k) (G152Hi k)}

theorem glue152
    (h1 : ∀ x ∈ P75Box, 0 < f263 x)
    (h2 : ∀ x ∈ P76Box, 0 < f263 x) :
    ∀ x ∈ G152Box, 0 < f263 x := by
  intro x hx
  simp only [G152Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((18608892311 : ℝ) / 3200000000)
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
    have hc' : ((18608892311 : ℝ) / 3200000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G152Lo, G152Hi, P76LoR, P76HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `151` (axis x6): box of `152` ∪ box of `155`. -/
noncomputable def G151Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G151Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G151Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G151Lo k) (G151Hi k)}

theorem glue151
    (h1 : ∀ x ∈ G152Box, 0 < f263 x)
    (h2 : ∀ x ∈ P77Box, 0 < f263 x) :
    ∀ x ∈ G151Box, 0 < f263 x := by
  intro x hx
  simp only [G151Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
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
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G151Lo, G151Hi, P77LoR, P77HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `147` (axis x6): box of `148` ∪ box of `151`. -/
noncomputable def G147Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G147Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G147Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G147Lo k) (G147Hi k)}

theorem glue147
    (h1 : ∀ x ∈ G148Box, 0 < f263 x)
    (h2 : ∀ x ∈ G151Box, 0 < f263 x) :
    ∀ x ∈ G147Box, 0 < f263 x := by
  intro x hx
  simp only [G147Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G147Lo, G147Hi, G148Lo, G148Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G147Lo, G147Hi, G151Lo, G151Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `141` (axis x6): box of `142` ∪ box of `147`. -/
noncomputable def G141Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G141Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G141Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G141Lo k) (G141Hi k)}

theorem glue141
    (h1 : ∀ x ∈ G142Box, 0 < f263 x)
    (h2 : ∀ x ∈ G147Box, 0 < f263 x) :
    ∀ x ∈ G141Box, 0 < f263 x := by
  intro x hx
  simp only [G141Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G141Lo, G141Hi, G142Lo, G142Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G141Lo, G141Hi, G147Lo, G147Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `157` (axis x4): box of `158` ∪ box of `159`. -/
noncomputable def G157Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G157Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((272551006603 : ℝ) / 64000000000)]
def G157Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G157Lo k) (G157Hi k)}

theorem glue157
    (h1 : ∀ x ∈ P78Box, 0 < f263 x)
    (h2 : ∀ x ∈ P79Box, 0 < f263 x) :
    ∀ x ∈ G157Box, 0 < f263 x := by
  intro x hx
  simp only [G157Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((18608892311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G157Lo, G157Hi, P78LoR, P78HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18608892311 : ℝ) / 3200000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G157Lo, G157Hi, P79LoR, P79HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `161` (axis x4): box of `162` ∪ box of `163`. -/
noncomputable def G161Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G161Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((2891020132059 : ℝ) / 640000000000)]
def G161Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G161Lo k) (G161Hi k)}

theorem glue161
    (h1 : ∀ x ∈ P80Box, 0 < f263 x)
    (h2 : ∀ x ∈ P81Box, 0 < f263 x) :
    ∀ x ∈ G161Box, 0 < f263 x := by
  intro x hx
  simp only [G161Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((18608892311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G161Lo, G161Hi, P80LoR, P80HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18608892311 : ℝ) / 3200000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G161Lo, G161Hi, P81LoR, P81HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `164` (axis x6): box of `165` ∪ box of `166`. -/
noncomputable def G164Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G164Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G164Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G164Lo k) (G164Hi k)}

theorem glue164
    (h1 : ∀ x ∈ P82Box, 0 < f263 x)
    (h2 : ∀ x ∈ P83Box, 0 < f263 x) :
    ∀ x ∈ G164Box, 0 < f263 x := by
  intro x hx
  simp only [G164Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G164Lo, G164Hi, P82LoR, P82HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G164Lo, G164Hi, P83LoR, P83HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `160` (axis x6): box of `161` ∪ box of `164`. -/
noncomputable def G160Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G160Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G160Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G160Lo k) (G160Hi k)}

theorem glue160
    (h1 : ∀ x ∈ G161Box, 0 < f263 x)
    (h2 : ∀ x ∈ G164Box, 0 < f263 x) :
    ∀ x ∈ G160Box, 0 < f263 x := by
  intro x hx
  simp only [G160Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G160Lo, G160Hi, G161Lo, G161Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G160Lo, G160Hi, G164Lo, G164Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `156` (axis x6): box of `157` ∪ box of `160`. -/
noncomputable def G156Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G156Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G156Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G156Lo k) (G156Hi k)}

theorem glue156
    (h1 : ∀ x ∈ G157Box, 0 < f263 x)
    (h2 : ∀ x ∈ G160Box, 0 < f263 x) :
    ∀ x ∈ G156Box, 0 < f263 x := by
  intro x hx
  simp only [G156Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G156Lo, G156Hi, G157Lo, G157Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G156Lo, G156Hi, G160Lo, G160Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `140` (axis x5): box of `141` ∪ box of `156`. -/
noncomputable def G140Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G140Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G140Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G140Lo k) (G140Hi k)}

theorem glue140
    (h1 : ∀ x ∈ G141Box, 0 < f263 x)
    (h2 : ∀ x ∈ G156Box, 0 < f263 x) :
    ∀ x ∈ G140Box, 0 < f263 x := by
  intro x hx
  simp only [G140Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G140Lo, G140Hi, G141Lo, G141Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G140Lo, G140Hi, G156Lo, G156Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `116` (axis x5): box of `117` ∪ box of `140`. -/
noncomputable def G116Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), (4 : ℝ)]
noncomputable def G116Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G116Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G116Lo k) (G116Hi k)}

theorem glue116
    (h1 : ∀ x ∈ G117Box, 0 < f263 x)
    (h2 : ∀ x ∈ G140Box, 0 < f263 x) :
    ∀ x ∈ G116Box, 0 < f263 x := by
  intro x hx
  simp only [G116Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G116Lo, G116Hi, G140Lo, G140Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `76` (axis x5): box of `77` ∪ box of `116`. -/
noncomputable def G76Lo : Fin 3 → ℝ := ![((444934549521 : ℝ) / 80000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G76Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G76Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G76Lo k) (G76Hi k)}

theorem glue76
    (h1 : ∀ x ∈ G77Box, 0 < f263 x)
    (h2 : ∀ x ∈ G116Box, 0 < f263 x) :
    ∀ x ∈ G76Box, 0 < f263 x := by
  intro x hx
  simp only [G76Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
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
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G76Lo, G76Hi, G116Lo, G116Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `0` (axis x4): box of `1` ∪ box of `76`. -/
noncomputable def G0Lo : Fin 3 → ℝ := ![((404359033013 : ℝ) / 80000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G0Hi : Fin 3 → ℝ := ![((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G0Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G0Lo k) (G0Hi k)}

theorem glue0
    (h1 : ∀ x ∈ G1Box, 0 < f263 x)
    (h2 : ∀ x ∈ G76Box, 0 < f263 x) :
    ∀ x ∈ G0Box, 0 < f263 x := by
  intro x hx
  simp only [G0Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((444934549521 : ℝ) / 80000000000)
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
    have hc' : ((444934549521 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G0Lo, G0Hi, G76Lo, G76Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- **The whole tree**: `0 < f263` on the cell root box
(84 pass leaves + 83 glue, applied bottom-up). -/
theorem cell5_root  : ∀ x ∈ G0Box, 0 < f263 x :=
  glue0 (glue1 (glue2 (glue3 (glue4 (glue5 (glue6 (P0leaf) (P1leaf)) (glue9 (P2leaf) (P3leaf))) (P4leaf)) (glue13 (glue14 (P5leaf) (P6leaf)) (glue17 (P7leaf) (P8leaf)))) (glue20 (glue21 (glue22 (glue23 (P9leaf) (P10leaf)) (P11leaf)) (glue27 (P12leaf) (P13leaf))) (glue30 (glue31 (P14leaf) (P15leaf)) (glue34 (P16leaf) (P17leaf))))) (glue37 (glue38 (glue39 (glue40 (P18leaf) (P19leaf)) (glue43 (P20leaf) (P21leaf))) (glue46 (glue47 (P22leaf) (P23leaf)) (glue50 (glue51 (P24leaf) (P25leaf)) (P26leaf)))) (glue55 (glue56 (glue57 (P27leaf) (P28leaf)) (glue60 (glue61 (P29leaf) (P30leaf)) (glue64 (P31leaf) (P32leaf)))) (glue67 (glue68 (P33leaf) (P34leaf)) (glue71 (P35leaf) (glue73 (P36leaf) (P37leaf))))))) (glue76 (glue77 (glue78 (glue79 (glue80 (glue81 (P38leaf) (P39leaf)) (P40leaf)) (glue85 (P41leaf) (P42leaf))) (glue88 (glue89 (glue90 (P43leaf) (P44leaf)) (P45leaf)) (glue94 (P46leaf) (P47leaf)))) (glue97 (glue98 (glue99 (P48leaf) (P49leaf)) (glue102 (glue103 (P50leaf) (P51leaf)) (P52leaf))) (glue107 (glue108 (P53leaf) (P54leaf)) (glue111 (glue112 (P55leaf) (P56leaf)) (P57leaf))))) (glue116 (glue117 (glue118 (glue119 (P58leaf) (P59leaf)) (glue122 (P60leaf) (glue124 (P61leaf) (P62leaf)))) (glue127 (glue128 (glue129 (P63leaf) (P64leaf)) (P65leaf)) (glue133 (glue134 (P66leaf) (P67leaf)) (glue137 (P68leaf) (P69leaf))))) (glue140 (glue141 (glue142 (P70leaf) (glue144 (P71leaf) (P72leaf))) (glue147 (glue148 (P73leaf) (P74leaf)) (glue151 (glue152 (P75leaf) (P76leaf)) (P77leaf)))) (glue156 (glue157 (P78leaf) (P79leaf)) (glue160 (glue161 (P80leaf) (P81leaf)) (glue164 (P82leaf) (P83leaf)))))))

#print axioms cell5_root

/-- **The tree in the bank-reduction `hcell` shape** (the same literals). -/
theorem cell5_hcell  : ∀ x : Fin 3 → ℝ,
    x 0 ∈ Set.Icc (((404359033013 : ℝ) / 80000000000)) (((485510066029 : ℝ) / 80000000000)) ∧
    x 1 ∈ Set.Icc ((4 : ℝ)) (((1611020132059 : ℝ) / 320000000000)) ∧
    x 2 ∈ Set.Icc ((4 : ℝ)) (((1611020132059 : ℝ) / 320000000000)) →
    0 < f263 x := by
  intro x hx
  refine cell5_root  x ?_
  intro k
  fin_cases k
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2

#print axioms cell5_hcell


end Wt0Sib.C5
end Kepler.Text.TaylorSecond
