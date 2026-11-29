/-
wt0 sibling-cell glue (prep-QZECFIC wt0,4) — lane `wt0-cells7-r1-w1`.

Each glue node is one 1-D split of the reconstructed bisection tree: the
parent box is the union of the two children boxes, so the parent's
`f263`-positivity follows from the children's.  No arithmetic.
-/
import Kepler.Text.TaylorSecond.Wt0W.Cell4Passes1
import Kepler.Text.TaylorSecond.Wt0W.Cell4Passes2
import Kepler.Text.TaylorSecond.Wt0W.Cell4Passes3
import Kepler.Text.TaylorSecond.Wt0W.Cell4Passes4

namespace Kepler.Text.TaylorSecond
namespace Wt0Sib.C4

open Kepler.Text
open HOL2
open Wt0Jet
open NLI2
open Wt0GI
open Wt0GILeaf
open Wt0Cell

set_option autoImplicit false


/-- glue `5` (axis x5): box of `6` ∪ box of `7`. -/
noncomputable def G5Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G5Hi : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((20654970607 : ℝ) / 4000000000)]
def G5Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G5Lo k) (G5Hi k)}

theorem glue5
    (h1 : ∀ x ∈ P0Box, 0 < f263 x)
    (h2 : ∀ x ∈ P1Box, 0 < f263 x) :
    ∀ x ∈ G5Box, 0 < f263 x := by
  intro x hx
  simp only [G5Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((528551006603 : ℝ) / 128000000000)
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
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G5Lo, G5Hi, P1LoR, P1HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `4` (axis x6): box of `5` ∪ box of `8`. -/
noncomputable def G4Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G4Hi : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((423443791267 : ℝ) / 80000000000)]
def G4Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G4Lo k) (G4Hi k)}

theorem glue4
    (h1 : ∀ x ∈ G5Box, 0 < f263 x)
    (h2 : ∀ x ∈ P2Box, 0 < f263 x) :
    ∀ x ∈ G4Box, 0 < f263 x := by
  intro x hx
  simp only [G4Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((20654970607 : ℝ) / 4000000000)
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
    have hc' : ((20654970607 : ℝ) / 4000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G4Lo, G4Hi, P2LoR, P2HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `10` (axis x6): box of `11` ∪ box of `12`. -/
noncomputable def G10Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((423443791267 : ℝ) / 80000000000)]
noncomputable def G10Hi : Fin 3 → ℝ := ![((660252251129 : ℝ) / 160000000000), ((272551006603 : ℝ) / 64000000000), ((444132549521 : ℝ) / 80000000000)]
def G10Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G10Lo k) (G10Hi k)}

theorem glue10
    (h1 : ∀ x ∈ P3Box, 0 < f263 x)
    (h2 : ∀ x ∈ P4Box, 0 < f263 x) :
    ∀ x ∈ G10Box, 0 < f263 x := by
  intro x hx
  simp only [G10Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((216894085197 : ℝ) / 40000000000)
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
    have hc' : ((216894085197 : ℝ) / 40000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G10Lo, G10Hi, P4LoR, P4HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `13` (axis x6): box of `14` ∪ box of `15`. -/
noncomputable def G13Lo : Fin 3 → ℝ := ![((660252251129 : ℝ) / 160000000000), (4 : ℝ), ((423443791267 : ℝ) / 80000000000)]
noncomputable def G13Hi : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((444132549521 : ℝ) / 80000000000)]
def G13Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G13Lo k) (G13Hi k)}

theorem glue13
    (h1 : ∀ x ∈ P5Box, 0 < f263 x)
    (h2 : ∀ x ∈ P6Box, 0 < f263 x) :
    ∀ x ∈ G13Box, 0 < f263 x := by
  intro x hx
  simp only [G13Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((216894085197 : ℝ) / 40000000000)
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
    have hc' : ((216894085197 : ℝ) / 40000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G13Lo, G13Hi, P6LoR, P6HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `9` (axis x4): box of `10` ∪ box of `13`. -/
noncomputable def G9Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((423443791267 : ℝ) / 80000000000)]
noncomputable def G9Hi : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((444132549521 : ℝ) / 80000000000)]
def G9Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G9Lo k) (G9Hi k)}

theorem glue9
    (h1 : ∀ x ∈ G10Box, 0 < f263 x)
    (h2 : ∀ x ∈ G13Box, 0 < f263 x) :
    ∀ x ∈ G9Box, 0 < f263 x := by
  intro x hx
  simp only [G9Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((660252251129 : ℝ) / 160000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G9Lo, G9Hi, G10Lo, G10Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((660252251129 : ℝ) / 160000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G9Lo, G9Hi, G13Lo, G13Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `3` (axis x6): box of `4` ∪ box of `9`. -/
noncomputable def G3Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G3Hi : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((444132549521 : ℝ) / 80000000000)]
def G3Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G3Lo k) (G3Hi k)}

theorem glue3
    (h1 : ∀ x ∈ G4Box, 0 < f263 x)
    (h2 : ∀ x ∈ G9Box, 0 < f263 x) :
    ∀ x ∈ G3Box, 0 < f263 x := by
  intro x hx
  simp only [G3Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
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
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G3Lo, G3Hi, G9Lo, G9Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `18` (axis x6): box of `19` ∪ box of `20`. -/
noncomputable def G18Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G18Hi : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), ((528551006603 : ℝ) / 128000000000), ((18592852311 : ℝ) / 3200000000)]
def G18Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G18Lo k) (G18Hi k)}

theorem glue18
    (h1 : ∀ x ∈ P7Box, 0 < f263 x)
    (h2 : ∀ x ∈ P8Box, 0 < f263 x) :
    ∀ x ∈ G18Box, 0 < f263 x := by
  intro x hx
  simp only [G18Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((56809616081 : ℝ) / 10000000000)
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
    have hc' : ((56809616081 : ℝ) / 10000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G18Lo, G18Hi, P8LoR, P8HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `21` (axis x6): box of `22` ∪ box of `23`. -/
noncomputable def G21Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G21Hi : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), ((528551006603 : ℝ) / 128000000000), ((485510066029 : ℝ) / 80000000000)]
def G21Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G21Lo k) (G21Hi k)}

theorem glue21
    (h1 : ∀ x ∈ P9Box, 0 < f263 x)
    (h2 : ∀ x ∈ P10Box, 0 < f263 x) :
    ∀ x ∈ G21Box, 0 < f263 x := by
  intro x hx
  simp only [G21Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((237582843451 : ℝ) / 40000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G21Lo, G21Hi, P9LoR, P9HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((237582843451 : ℝ) / 40000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G21Lo, G21Hi, P10LoR, P10HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `17` (axis x6): box of `18` ∪ box of `21`. -/
noncomputable def G17Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G17Hi : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), ((528551006603 : ℝ) / 128000000000), ((485510066029 : ℝ) / 80000000000)]
def G17Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G17Lo k) (G17Hi k)}

theorem glue17
    (h1 : ∀ x ∈ G18Box, 0 < f263 x)
    (h2 : ∀ x ∈ G21Box, 0 < f263 x) :
    ∀ x ∈ G17Box, 0 < f263 x := by
  intro x hx
  simp only [G17Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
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
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G17Lo, G17Hi, G21Lo, G21Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `25` (axis x6): box of `26` ∪ box of `27`. -/
noncomputable def G25Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((528551006603 : ℝ) / 128000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G25Hi : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((18592852311 : ℝ) / 3200000000)]
def G25Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G25Lo k) (G25Hi k)}

theorem glue25
    (h1 : ∀ x ∈ P11Box, 0 < f263 x)
    (h2 : ∀ x ∈ P12Box, 0 < f263 x) :
    ∀ x ∈ G25Box, 0 < f263 x := by
  intro x hx
  simp only [G25Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((56809616081 : ℝ) / 10000000000)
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
    have hc' : ((56809616081 : ℝ) / 10000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G25Lo, G25Hi, P12LoR, P12HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `28` (axis x6): box of `29` ∪ box of `30`. -/
noncomputable def G28Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((528551006603 : ℝ) / 128000000000), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G28Hi : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((485510066029 : ℝ) / 80000000000)]
def G28Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G28Lo k) (G28Hi k)}

theorem glue28
    (h1 : ∀ x ∈ P13Box, 0 < f263 x)
    (h2 : ∀ x ∈ P14Box, 0 < f263 x) :
    ∀ x ∈ G28Box, 0 < f263 x := by
  intro x hx
  simp only [G28Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((237582843451 : ℝ) / 40000000000)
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
    have hc' : ((237582843451 : ℝ) / 40000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G28Lo, G28Hi, P14LoR, P14HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `24` (axis x6): box of `25` ∪ box of `28`. -/
noncomputable def G24Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((528551006603 : ℝ) / 128000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G24Hi : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((485510066029 : ℝ) / 80000000000)]
def G24Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G24Lo k) (G24Hi k)}

theorem glue24
    (h1 : ∀ x ∈ G25Box, 0 < f263 x)
    (h2 : ∀ x ∈ G28Box, 0 < f263 x) :
    ∀ x ∈ G24Box, 0 < f263 x := by
  intro x hx
  simp only [G24Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G24Lo, G24Hi, G25Lo, G25Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G24Lo, G24Hi, G28Lo, G28Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `16` (axis x5): box of `17` ∪ box of `24`. -/
noncomputable def G16Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G16Hi : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((485510066029 : ℝ) / 80000000000)]
def G16Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G16Lo k) (G16Hi k)}

theorem glue16
    (h1 : ∀ x ∈ G17Box, 0 < f263 x)
    (h2 : ∀ x ∈ G24Box, 0 < f263 x) :
    ∀ x ∈ G16Box, 0 < f263 x := by
  intro x hx
  simp only [G16Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((528551006603 : ℝ) / 128000000000)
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
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G16Lo, G16Hi, G24Lo, G24Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `2` (axis x6): box of `3` ∪ box of `16`. -/
noncomputable def G2Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G2Hi : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((485510066029 : ℝ) / 80000000000)]
def G2Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G2Lo k) (G2Hi k)}

theorem glue2
    (h1 : ∀ x ∈ G3Box, 0 < f263 x)
    (h2 : ∀ x ∈ G16Box, 0 < f263 x) :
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
      simp only [G2Lo, G2Hi, G16Lo, G16Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `35` (axis x6): box of `36` ∪ box of `37`. -/
noncomputable def G35Lo : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), (4 : ℝ), ((423443791267 : ℝ) / 80000000000)]
noncomputable def G35Hi : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((272551006603 : ℝ) / 64000000000), ((444132549521 : ℝ) / 80000000000)]
def G35Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G35Lo k) (G35Hi k)}

theorem glue35
    (h1 : ∀ x ∈ P16Box, 0 < f263 x)
    (h2 : ∀ x ∈ P17Box, 0 < f263 x) :
    ∀ x ∈ G35Box, 0 < f263 x := by
  intro x hx
  simp only [G35Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((216894085197 : ℝ) / 40000000000)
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
    have hc' : ((216894085197 : ℝ) / 40000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G35Lo, G35Hi, P17LoR, P17HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `33` (axis x6): box of `34` ∪ box of `35`. -/
noncomputable def G33Lo : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G33Hi : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((272551006603 : ℝ) / 64000000000), ((444132549521 : ℝ) / 80000000000)]
def G33Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G33Lo k) (G33Hi k)}

theorem glue33
    (h1 : ∀ x ∈ P15Box, 0 < f263 x)
    (h2 : ∀ x ∈ G35Box, 0 < f263 x) :
    ∀ x ∈ G33Box, 0 < f263 x := by
  intro x hx
  simp only [G33Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G33Lo, G33Hi, P15LoR, P15HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G33Lo, G33Hi, G35Lo, G35Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `39` (axis x6): box of `40` ∪ box of `41`. -/
noncomputable def G39Lo : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), (4 : ℝ), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G39Hi : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((272551006603 : ℝ) / 64000000000), ((18592852311 : ℝ) / 3200000000)]
def G39Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G39Lo k) (G39Hi k)}

theorem glue39
    (h1 : ∀ x ∈ P18Box, 0 < f263 x)
    (h2 : ∀ x ∈ P19Box, 0 < f263 x) :
    ∀ x ∈ G39Box, 0 < f263 x := by
  intro x hx
  simp only [G39Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((56809616081 : ℝ) / 10000000000)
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
    have hc' : ((56809616081 : ℝ) / 10000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G39Lo, G39Hi, P19LoR, P19HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `42` (axis x6): box of `43` ∪ box of `44`. -/
noncomputable def G42Lo : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), (4 : ℝ), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G42Hi : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((272551006603 : ℝ) / 64000000000), ((485510066029 : ℝ) / 80000000000)]
def G42Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G42Lo k) (G42Hi k)}

theorem glue42
    (h1 : ∀ x ∈ P20Box, 0 < f263 x)
    (h2 : ∀ x ∈ P21Box, 0 < f263 x) :
    ∀ x ∈ G42Box, 0 < f263 x := by
  intro x hx
  simp only [G42Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((237582843451 : ℝ) / 40000000000)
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
    have hc' : ((237582843451 : ℝ) / 40000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G42Lo, G42Hi, P21LoR, P21HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `38` (axis x6): box of `39` ∪ box of `42`. -/
noncomputable def G38Lo : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), (4 : ℝ), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G38Hi : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((272551006603 : ℝ) / 64000000000), ((485510066029 : ℝ) / 80000000000)]
def G38Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G38Lo k) (G38Hi k)}

theorem glue38
    (h1 : ∀ x ∈ G39Box, 0 < f263 x)
    (h2 : ∀ x ∈ G42Box, 0 < f263 x) :
    ∀ x ∈ G38Box, 0 < f263 x := by
  intro x hx
  simp only [G38Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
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
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G38Lo, G38Hi, G42Lo, G42Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `32` (axis x6): box of `33` ∪ box of `38`. -/
noncomputable def G32Lo : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G32Hi : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((272551006603 : ℝ) / 64000000000), ((485510066029 : ℝ) / 80000000000)]
def G32Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G32Lo k) (G32Hi k)}

theorem glue32
    (h1 : ∀ x ∈ G33Box, 0 < f263 x)
    (h2 : ∀ x ∈ G38Box, 0 < f263 x) :
    ∀ x ∈ G32Box, 0 < f263 x := by
  intro x hx
  simp only [G32Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((444132549521 : ℝ) / 80000000000)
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
    have hc' : ((444132549521 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G32Lo, G32Hi, G38Lo, G38Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `47` (axis x6): box of `48` ∪ box of `49`. -/
noncomputable def G47Lo : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G47Hi : Fin 3 → ℝ := ![((364716753387 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((444132549521 : ℝ) / 80000000000)]
def G47Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G47Lo k) (G47Hi k)}

theorem glue47
    (h1 : ∀ x ∈ P22Box, 0 < f263 x)
    (h2 : ∀ x ∈ P23Box, 0 < f263 x) :
    ∀ x ∈ G47Box, 0 < f263 x := by
  intro x hx
  simp only [G47Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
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
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G47Lo, G47Hi, P23LoR, P23HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `52` (axis x6): box of `53` ∪ box of `54`. -/
noncomputable def G52Lo : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), (4 : ℝ), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G52Hi : Fin 3 → ℝ := ![((364716753387 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((485510066029 : ℝ) / 80000000000)]
def G52Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G52Lo k) (G52Hi k)}

theorem glue52
    (h1 : ∀ x ∈ P25Box, 0 < f263 x)
    (h2 : ∀ x ∈ P26Box, 0 < f263 x) :
    ∀ x ∈ G52Box, 0 < f263 x := by
  intro x hx
  simp only [G52Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((237582843451 : ℝ) / 40000000000)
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
    have hc' : ((237582843451 : ℝ) / 40000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G52Lo, G52Hi, P26LoR, P26HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `50` (axis x6): box of `51` ∪ box of `52`. -/
noncomputable def G50Lo : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), (4 : ℝ), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G50Hi : Fin 3 → ℝ := ![((364716753387 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((485510066029 : ℝ) / 80000000000)]
def G50Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G50Lo k) (G50Hi k)}

theorem glue50
    (h1 : ∀ x ∈ P24Box, 0 < f263 x)
    (h2 : ∀ x ∈ G52Box, 0 < f263 x) :
    ∀ x ∈ G50Box, 0 < f263 x := by
  intro x hx
  simp only [G50Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G50Lo, G50Hi, P24LoR, P24HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G50Lo, G50Hi, G52Lo, G52Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `46` (axis x6): box of `47` ∪ box of `50`. -/
noncomputable def G46Lo : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G46Hi : Fin 3 → ℝ := ![((364716753387 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((485510066029 : ℝ) / 80000000000)]
def G46Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G46Lo k) (G46Hi k)}

theorem glue46
    (h1 : ∀ x ∈ G47Box, 0 < f263 x)
    (h2 : ∀ x ∈ G50Box, 0 < f263 x) :
    ∀ x ∈ G46Box, 0 < f263 x := by
  intro x hx
  simp only [G46Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((444132549521 : ℝ) / 80000000000)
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
    have hc' : ((444132549521 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G46Lo, G46Hi, G50Lo, G50Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `56` (axis x6): box of `57` ∪ box of `58`. -/
noncomputable def G56Lo : Fin 3 → ℝ := ![((364716753387 : ℝ) / 80000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G56Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((272551006603 : ℝ) / 64000000000), ((444132549521 : ℝ) / 80000000000)]
def G56Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G56Lo k) (G56Hi k)}

theorem glue56
    (h1 : ∀ x ∈ P27Box, 0 < f263 x)
    (h2 : ∀ x ∈ P28Box, 0 < f263 x) :
    ∀ x ∈ G56Box, 0 < f263 x := by
  intro x hx
  simp only [G56Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G56Lo, G56Hi, P27LoR, P27HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G56Lo, G56Hi, P28LoR, P28HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `59` (axis x6): box of `60` ∪ box of `61`. -/
noncomputable def G59Lo : Fin 3 → ℝ := ![((364716753387 : ℝ) / 80000000000), (4 : ℝ), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G59Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((272551006603 : ℝ) / 64000000000), ((485510066029 : ℝ) / 80000000000)]
def G59Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G59Lo k) (G59Hi k)}

theorem glue59
    (h1 : ∀ x ∈ P29Box, 0 < f263 x)
    (h2 : ∀ x ∈ P30Box, 0 < f263 x) :
    ∀ x ∈ G59Box, 0 < f263 x := by
  intro x hx
  simp only [G59Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G59Lo, G59Hi, P29LoR, P29HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G59Lo, G59Hi, P30LoR, P30HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `55` (axis x6): box of `56` ∪ box of `59`. -/
noncomputable def G55Lo : Fin 3 → ℝ := ![((364716753387 : ℝ) / 80000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G55Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((272551006603 : ℝ) / 64000000000), ((485510066029 : ℝ) / 80000000000)]
def G55Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G55Lo k) (G55Hi k)}

theorem glue55
    (h1 : ∀ x ∈ G56Box, 0 < f263 x)
    (h2 : ∀ x ∈ G59Box, 0 < f263 x) :
    ∀ x ∈ G55Box, 0 < f263 x := by
  intro x hx
  simp only [G55Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((444132549521 : ℝ) / 80000000000)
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
    have hc' : ((444132549521 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G55Lo, G55Hi, G59Lo, G59Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `45` (axis x4): box of `46` ∪ box of `55`. -/
noncomputable def G45Lo : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G45Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((272551006603 : ℝ) / 64000000000), ((485510066029 : ℝ) / 80000000000)]
def G45Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G45Lo k) (G45Hi k)}

theorem glue45
    (h1 : ∀ x ∈ G46Box, 0 < f263 x)
    (h2 : ∀ x ∈ G55Box, 0 < f263 x) :
    ∀ x ∈ G45Box, 0 < f263 x := by
  intro x hx
  simp only [G45Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((364716753387 : ℝ) / 80000000000)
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
    have hc' : ((364716753387 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G45Lo, G45Hi, G55Lo, G55Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `31` (axis x4): box of `32` ∪ box of `45`. -/
noncomputable def G31Lo : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G31Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((272551006603 : ℝ) / 64000000000), ((485510066029 : ℝ) / 80000000000)]
def G31Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G31Lo k) (G31Hi k)}

theorem glue31
    (h1 : ∀ x ∈ G32Box, 0 < f263 x)
    (h2 : ∀ x ∈ G45Box, 0 < f263 x) :
    ∀ x ∈ G31Box, 0 < f263 x := by
  intro x hx
  simp only [G31Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((175440251129 : ℝ) / 40000000000)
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
    have hc' : ((175440251129 : ℝ) / 40000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G31Lo, G31Hi, G45Lo, G45Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `1` (axis x4): box of `2` ∪ box of `31`. -/
noncomputable def G1Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G1Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((272551006603 : ℝ) / 64000000000), ((485510066029 : ℝ) / 80000000000)]
def G1Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G1Lo k) (G1Hi k)}

theorem glue1
    (h1 : ∀ x ∈ G2Box, 0 < f263 x)
    (h2 : ∀ x ∈ G31Box, 0 < f263 x) :
    ∀ x ∈ G1Box, 0 < f263 x := by
  intro x hx
  simp only [G1Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((337044251129 : ℝ) / 80000000000)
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
    have hc' : ((337044251129 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G1Lo, G1Hi, G31Lo, G31Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `66` (axis x4): box of `67` ∪ box of `68`. -/
noncomputable def G66Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G66Hi : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((2891020132059 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000)]
def G66Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G66Lo k) (G66Hi k)}

theorem glue66
    (h1 : ∀ x ∈ P31Box, 0 < f263 x)
    (h2 : ∀ x ∈ P32Box, 0 < f263 x) :
    ∀ x ∈ G66Box, 0 < f263 x := by
  intro x hx
  simp only [G66Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((337044251129 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G66Lo, G66Hi, P31LoR, P31HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((337044251129 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G66Lo, G66Hi, P32LoR, P32HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `69` (axis x5): box of `70` ∪ box of `71`. -/
noncomputable def G69Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((2891020132059 : ℝ) / 640000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G69Hi : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((1611020132059 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000)]
def G69Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G69Lo k) (G69Hi k)}

theorem glue69
    (h1 : ∀ x ∈ P33Box, 0 < f263 x)
    (h2 : ∀ x ∈ P34Box, 0 < f263 x) :
    ∀ x ∈ G69Box, 0 < f263 x := by
  intro x hx
  simp only [G69Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3056530198089 : ℝ) / 640000000000)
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
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G69Lo, G69Hi, P34LoR, P34HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `65` (axis x5): box of `66` ∪ box of `69`. -/
noncomputable def G65Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G65Hi : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((1611020132059 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000)]
def G65Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G65Lo k) (G65Hi k)}

theorem glue65
    (h1 : ∀ x ∈ G66Box, 0 < f263 x)
    (h2 : ∀ x ∈ G69Box, 0 < f263 x) :
    ∀ x ∈ G65Box, 0 < f263 x := by
  intro x hx
  simp only [G65Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G65Lo, G65Hi, G69Lo, G69Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `74` (axis x5): box of `75` ∪ box of `76`. -/
noncomputable def G74Lo : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((2891020132059 : ℝ) / 640000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G74Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((1611020132059 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000)]
def G74Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G74Lo k) (G74Hi k)}

theorem glue74
    (h1 : ∀ x ∈ P36Box, 0 < f263 x)
    (h2 : ∀ x ∈ P37Box, 0 < f263 x) :
    ∀ x ∈ G74Box, 0 < f263 x := by
  intro x hx
  simp only [G74Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3056530198089 : ℝ) / 640000000000)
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
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G74Lo, G74Hi, P37LoR, P37HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `72` (axis x5): box of `73` ∪ box of `74`. -/
noncomputable def G72Lo : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((272551006603 : ℝ) / 64000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G72Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((1611020132059 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000)]
def G72Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G72Lo k) (G72Hi k)}

theorem glue72
    (h1 : ∀ x ∈ P35Box, 0 < f263 x)
    (h2 : ∀ x ∈ G74Box, 0 < f263 x) :
    ∀ x ∈ G72Box, 0 < f263 x := by
  intro x hx
  simp only [G72Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G72Lo, G72Hi, G74Lo, G74Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `64` (axis x4): box of `65` ∪ box of `72`. -/
noncomputable def G64Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G64Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((1611020132059 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000)]
def G64Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G64Lo k) (G64Hi k)}

theorem glue64
    (h1 : ∀ x ∈ G65Box, 0 < f263 x)
    (h2 : ∀ x ∈ G72Box, 0 < f263 x) :
    ∀ x ∈ G64Box, 0 < f263 x := by
  intro x hx
  simp only [G64Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((175440251129 : ℝ) / 40000000000)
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
    have hc' : ((175440251129 : ℝ) / 40000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G64Lo, G64Hi, G72Lo, G72Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `79` (axis x4): box of `80` ∪ box of `81`. -/
noncomputable def G79Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), ((423443791267 : ℝ) / 80000000000)]
noncomputable def G79Hi : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
def G79Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G79Lo k) (G79Hi k)}

theorem glue79
    (h1 : ∀ x ∈ P38Box, 0 < f263 x)
    (h2 : ∀ x ∈ P39Box, 0 < f263 x) :
    ∀ x ∈ G79Box, 0 < f263 x := by
  intro x hx
  simp only [G79Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((337044251129 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G79Lo, G79Hi, P38LoR, P38HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((337044251129 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G79Lo, G79Hi, P39LoR, P39HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `83` (axis x4): box of `84` ∪ box of `85`. -/
noncomputable def G83Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((2891020132059 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000)]
noncomputable def G83Hi : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((3056530198089 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
def G83Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G83Lo k) (G83Hi k)}

theorem glue83
    (h1 : ∀ x ∈ P40Box, 0 < f263 x)
    (h2 : ∀ x ∈ P41Box, 0 < f263 x) :
    ∀ x ∈ G83Box, 0 < f263 x := by
  intro x hx
  simp only [G83Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((337044251129 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G83Lo, G83Hi, P40LoR, P40HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((337044251129 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G83Lo, G83Hi, P41LoR, P41HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `82` (axis x5): box of `83` ∪ box of `86`. -/
noncomputable def G82Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((2891020132059 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000)]
noncomputable def G82Hi : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((1611020132059 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000)]
def G82Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G82Lo k) (G82Hi k)}

theorem glue82
    (h1 : ∀ x ∈ G83Box, 0 < f263 x)
    (h2 : ∀ x ∈ P42Box, 0 < f263 x) :
    ∀ x ∈ G82Box, 0 < f263 x := by
  intro x hx
  simp only [G82Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G82Lo, G82Hi, G83Lo, G83Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G82Lo, G82Hi, P42LoR, P42HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `78` (axis x5): box of `79` ∪ box of `82`. -/
noncomputable def G78Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), ((423443791267 : ℝ) / 80000000000)]
noncomputable def G78Hi : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((1611020132059 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000)]
def G78Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G78Lo k) (G78Hi k)}

theorem glue78
    (h1 : ∀ x ∈ G79Box, 0 < f263 x)
    (h2 : ∀ x ∈ G82Box, 0 < f263 x) :
    ∀ x ∈ G78Box, 0 < f263 x := by
  intro x hx
  simp only [G78Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G78Lo, G78Hi, G82Lo, G82Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `89` (axis x5): box of `90` ∪ box of `91`. -/
noncomputable def G89Lo : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((2891020132059 : ℝ) / 640000000000), ((423443791267 : ℝ) / 80000000000)]
noncomputable def G89Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((1611020132059 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000)]
def G89Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G89Lo k) (G89Hi k)}

theorem glue89
    (h1 : ∀ x ∈ P44Box, 0 < f263 x)
    (h2 : ∀ x ∈ P45Box, 0 < f263 x) :
    ∀ x ∈ G89Box, 0 < f263 x := by
  intro x hx
  simp only [G89Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G89Lo, G89Hi, P44LoR, P44HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G89Lo, G89Hi, P45LoR, P45HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `87` (axis x5): box of `88` ∪ box of `89`. -/
noncomputable def G87Lo : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((272551006603 : ℝ) / 64000000000), ((423443791267 : ℝ) / 80000000000)]
noncomputable def G87Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((1611020132059 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000)]
def G87Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G87Lo k) (G87Hi k)}

theorem glue87
    (h1 : ∀ x ∈ P43Box, 0 < f263 x)
    (h2 : ∀ x ∈ G89Box, 0 < f263 x) :
    ∀ x ∈ G87Box, 0 < f263 x := by
  intro x hx
  simp only [G87Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G87Lo, G87Hi, P43LoR, P43HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G87Lo, G87Hi, G89Lo, G89Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `77` (axis x4): box of `78` ∪ box of `87`. -/
noncomputable def G77Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), ((423443791267 : ℝ) / 80000000000)]
noncomputable def G77Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((1611020132059 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000)]
def G77Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G77Lo k) (G77Hi k)}

theorem glue77
    (h1 : ∀ x ∈ G78Box, 0 < f263 x)
    (h2 : ∀ x ∈ G87Box, 0 < f263 x) :
    ∀ x ∈ G77Box, 0 < f263 x := by
  intro x hx
  simp only [G77Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((175440251129 : ℝ) / 40000000000)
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
    have hc' : ((175440251129 : ℝ) / 40000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G77Lo, G77Hi, G87Lo, G87Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `63` (axis x6): box of `64` ∪ box of `77`. -/
noncomputable def G63Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G63Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((1611020132059 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000)]
def G63Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G63Lo k) (G63Hi k)}

theorem glue63
    (h1 : ∀ x ∈ G64Box, 0 < f263 x)
    (h2 : ∀ x ∈ G77Box, 0 < f263 x) :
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
      simp only [G63Lo, G63Hi, G77Lo, G77Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `96` (axis x6): box of `97` ∪ box of `98`. -/
noncomputable def G96Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G96Hi : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000)]
def G96Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G96Lo k) (G96Hi k)}

theorem glue96
    (h1 : ∀ x ∈ P47Box, 0 < f263 x)
    (h2 : ∀ x ∈ P48Box, 0 < f263 x) :
    ∀ x ∈ G96Box, 0 < f263 x := by
  intro x hx
  simp only [G96Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((237582843451 : ℝ) / 40000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G96Lo, G96Hi, P47LoR, P47HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((237582843451 : ℝ) / 40000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G96Lo, G96Hi, P48LoR, P48HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `94` (axis x6): box of `95` ∪ box of `96`. -/
noncomputable def G94Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G94Hi : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000)]
def G94Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G94Lo k) (G94Hi k)}

theorem glue94
    (h1 : ∀ x ∈ P46Box, 0 < f263 x)
    (h2 : ∀ x ∈ G96Box, 0 < f263 x) :
    ∀ x ∈ G94Box, 0 < f263 x := by
  intro x hx
  simp only [G94Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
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
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G94Lo, G94Hi, G96Lo, G96Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `100` (axis x6): box of `101` ∪ box of `102`. -/
noncomputable def G100Lo : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G100Hi : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((2891020132059 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000)]
def G100Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G100Lo k) (G100Hi k)}

theorem glue100
    (h1 : ∀ x ∈ P49Box, 0 < f263 x)
    (h2 : ∀ x ∈ P50Box, 0 < f263 x) :
    ∀ x ∈ G100Box, 0 < f263 x := by
  intro x hx
  simp only [G100Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G100Lo, G100Hi, P49LoR, P49HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G100Lo, G100Hi, P50LoR, P50HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `105` (axis x4): box of `106` ∪ box of `107`. -/
noncomputable def G105Lo : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((272551006603 : ℝ) / 64000000000), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G105Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((2891020132059 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000)]
def G105Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G105Lo k) (G105Hi k)}

theorem glue105
    (h1 : ∀ x ∈ P52Box, 0 < f263 x)
    (h2 : ∀ x ∈ P53Box, 0 < f263 x) :
    ∀ x ∈ G105Box, 0 < f263 x := by
  intro x hx
  simp only [G105Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((364716753387 : ℝ) / 80000000000)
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
    have hc' : ((364716753387 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G105Lo, G105Hi, P53LoR, P53HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `103` (axis x6): box of `104` ∪ box of `105`. -/
noncomputable def G103Lo : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((272551006603 : ℝ) / 64000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G103Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((2891020132059 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000)]
def G103Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G103Lo k) (G103Hi k)}

theorem glue103
    (h1 : ∀ x ∈ P51Box, 0 < f263 x)
    (h2 : ∀ x ∈ G105Box, 0 < f263 x) :
    ∀ x ∈ G103Box, 0 < f263 x := by
  intro x hx
  simp only [G103Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G103Lo, G103Hi, P51LoR, P51HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G103Lo, G103Hi, G105Lo, G105Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `99` (axis x4): box of `100` ∪ box of `103`. -/
noncomputable def G99Lo : Fin 3 → ℝ := ![((337044251129 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G99Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((2891020132059 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000)]
def G99Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G99Lo k) (G99Hi k)}

theorem glue99
    (h1 : ∀ x ∈ G100Box, 0 < f263 x)
    (h2 : ∀ x ∈ G103Box, 0 < f263 x) :
    ∀ x ∈ G99Box, 0 < f263 x := by
  intro x hx
  simp only [G99Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((175440251129 : ℝ) / 40000000000)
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
    have hc' : ((175440251129 : ℝ) / 40000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G99Lo, G99Hi, G103Lo, G103Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `93` (axis x4): box of `94` ∪ box of `99`. -/
noncomputable def G93Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G93Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((2891020132059 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000)]
def G93Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G93Lo k) (G93Hi k)}

theorem glue93
    (h1 : ∀ x ∈ G94Box, 0 < f263 x)
    (h2 : ∀ x ∈ G99Box, 0 < f263 x) :
    ∀ x ∈ G93Box, 0 < f263 x := by
  intro x hx
  simp only [G93Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((337044251129 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G93Lo, G93Hi, G94Lo, G94Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((337044251129 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G93Lo, G93Hi, G99Lo, G99Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `111` (axis x4): box of `112` ∪ box of `113`. -/
noncomputable def G111Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G111Hi : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((3056530198089 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000)]
def G111Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G111Lo k) (G111Hi k)}

theorem glue111
    (h1 : ∀ x ∈ P54Box, 0 < f263 x)
    (h2 : ∀ x ∈ P55Box, 0 < f263 x) :
    ∀ x ∈ G111Box, 0 < f263 x := by
  intro x hx
  simp only [G111Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((337044251129 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G111Lo, G111Hi, P54LoR, P54HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((337044251129 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G111Lo, G111Hi, P55LoR, P55HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `110` (axis x5): box of `111` ∪ box of `114`. -/
noncomputable def G110Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G110Hi : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((1611020132059 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000)]
def G110Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G110Lo k) (G110Hi k)}

theorem glue110
    (h1 : ∀ x ∈ G111Box, 0 < f263 x)
    (h2 : ∀ x ∈ P56Box, 0 < f263 x) :
    ∀ x ∈ G110Box, 0 < f263 x := by
  intro x hx
  simp only [G110Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3056530198089 : ℝ) / 640000000000)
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
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G110Lo, G110Hi, P56LoR, P56HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `115` (axis x5): box of `116` ∪ box of `117`. -/
noncomputable def G115Lo : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G115Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((1611020132059 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000)]
def G115Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G115Lo k) (G115Hi k)}

theorem glue115
    (h1 : ∀ x ∈ P57Box, 0 < f263 x)
    (h2 : ∀ x ∈ P58Box, 0 < f263 x) :
    ∀ x ∈ G115Box, 0 < f263 x := by
  intro x hx
  simp only [G115Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G115Lo, G115Hi, P57LoR, P57HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G115Lo, G115Hi, P58LoR, P58HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `109` (axis x4): box of `110` ∪ box of `115`. -/
noncomputable def G109Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G109Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((1611020132059 : ℝ) / 320000000000), ((18592852311 : ℝ) / 3200000000)]
def G109Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G109Lo k) (G109Hi k)}

theorem glue109
    (h1 : ∀ x ∈ G110Box, 0 < f263 x)
    (h2 : ∀ x ∈ G115Box, 0 < f263 x) :
    ∀ x ∈ G109Box, 0 < f263 x := by
  intro x hx
  simp only [G109Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((175440251129 : ℝ) / 40000000000)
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
    have hc' : ((175440251129 : ℝ) / 40000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G109Lo, G109Hi, G115Lo, G115Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `120` (axis x4): box of `121` ∪ box of `122`. -/
noncomputable def G120Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((2891020132059 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G120Hi : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((3056530198089 : ℝ) / 640000000000), ((485510066029 : ℝ) / 80000000000)]
def G120Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G120Lo k) (G120Hi k)}

theorem glue120
    (h1 : ∀ x ∈ P59Box, 0 < f263 x)
    (h2 : ∀ x ∈ P60Box, 0 < f263 x) :
    ∀ x ∈ G120Box, 0 < f263 x := by
  intro x hx
  simp only [G120Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((337044251129 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G120Lo, G120Hi, P59LoR, P59HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((337044251129 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G120Lo, G120Hi, P60LoR, P60HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `119` (axis x5): box of `120` ∪ box of `123`. -/
noncomputable def G119Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((2891020132059 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G119Hi : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G119Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G119Lo k) (G119Hi k)}

theorem glue119
    (h1 : ∀ x ∈ G120Box, 0 < f263 x)
    (h2 : ∀ x ∈ P61Box, 0 < f263 x) :
    ∀ x ∈ G119Box, 0 < f263 x := by
  intro x hx
  simp only [G119Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G119Lo, G119Hi, G120Lo, G120Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G119Lo, G119Hi, P61LoR, P61HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `124` (axis x5): box of `125` ∪ box of `126`. -/
noncomputable def G124Lo : Fin 3 → ℝ := ![((175440251129 : ℝ) / 40000000000), ((2891020132059 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G124Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G124Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G124Lo k) (G124Hi k)}

theorem glue124
    (h1 : ∀ x ∈ P62Box, 0 < f263 x)
    (h2 : ∀ x ∈ P63Box, 0 < f263 x) :
    ∀ x ∈ G124Box, 0 < f263 x := by
  intro x hx
  simp only [G124Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G124Lo, G124Hi, P62LoR, P62HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G124Lo, G124Hi, P63LoR, P63HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `118` (axis x4): box of `119` ∪ box of `124`. -/
noncomputable def G118Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((2891020132059 : ℝ) / 640000000000), ((18592852311 : ℝ) / 3200000000)]
noncomputable def G118Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G118Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G118Lo k) (G118Hi k)}

theorem glue118
    (h1 : ∀ x ∈ G119Box, 0 < f263 x)
    (h2 : ∀ x ∈ G124Box, 0 < f263 x) :
    ∀ x ∈ G118Box, 0 < f263 x := by
  intro x hx
  simp only [G118Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((175440251129 : ℝ) / 40000000000)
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
    have hc' : ((175440251129 : ℝ) / 40000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G118Lo, G118Hi, G124Lo, G124Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `108` (axis x6): box of `109` ∪ box of `118`. -/
noncomputable def G108Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((2891020132059 : ℝ) / 640000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G108Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G108Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G108Lo k) (G108Hi k)}

theorem glue108
    (h1 : ∀ x ∈ G109Box, 0 < f263 x)
    (h2 : ∀ x ∈ G118Box, 0 < f263 x) :
    ∀ x ∈ G108Box, 0 < f263 x := by
  intro x hx
  simp only [G108Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G108Lo, G108Hi, G109Lo, G109Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G108Lo, G108Hi, G118Lo, G118Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `92` (axis x5): box of `93` ∪ box of `108`. -/
noncomputable def G92Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), ((444132549521 : ℝ) / 80000000000)]
noncomputable def G92Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G92Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G92Lo k) (G92Hi k)}

theorem glue92
    (h1 : ∀ x ∈ G93Box, 0 < f263 x)
    (h2 : ∀ x ∈ G108Box, 0 < f263 x) :
    ∀ x ∈ G92Box, 0 < f263 x := by
  intro x hx
  simp only [G92Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G92Lo, G92Hi, G93Lo, G93Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G92Lo, G92Hi, G108Lo, G108Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `62` (axis x6): box of `63` ∪ box of `92`. -/
noncomputable def G62Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G62Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G62Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G62Lo k) (G62Hi k)}

theorem glue62
    (h1 : ∀ x ∈ G63Box, 0 < f263 x)
    (h2 : ∀ x ∈ G92Box, 0 < f263 x) :
    ∀ x ∈ G62Box, 0 < f263 x := by
  intro x hx
  simp only [G62Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((444132549521 : ℝ) / 80000000000)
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
    have hc' : ((444132549521 : ℝ) / 80000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G62Lo, G62Hi, G92Lo, G92Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `0` (axis x5): box of `1` ∪ box of `62`. -/
noncomputable def G0Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((402755033013 : ℝ) / 80000000000)]
noncomputable def G0Hi : Fin 3 → ℝ := ![((94638251129 : ℝ) / 20000000000), ((1611020132059 : ℝ) / 320000000000), ((485510066029 : ℝ) / 80000000000)]
def G0Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G0Lo k) (G0Hi k)}

theorem glue0
    (h1 : ∀ x ∈ G1Box, 0 < f263 x)
    (h2 : ∀ x ∈ G62Box, 0 < f263 x) :
    ∀ x ∈ G0Box, 0 < f263 x := by
  intro x hx
  simp only [G0Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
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
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G0Lo, G0Hi, G62Lo, G62Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- **The whole tree**: `0 < f263` on the cell root box
(64 pass leaves + 63 glue, applied bottom-up). -/
theorem cell4_root  : ∀ x ∈ G0Box, 0 < f263 x :=
  glue0 (glue1 (glue2 (glue3 (glue4 (glue5 (P0leaf) (P1leaf)) (P2leaf)) (glue9 (glue10 (P3leaf) (P4leaf)) (glue13 (P5leaf) (P6leaf)))) (glue16 (glue17 (glue18 (P7leaf) (P8leaf)) (glue21 (P9leaf) (P10leaf))) (glue24 (glue25 (P11leaf) (P12leaf)) (glue28 (P13leaf) (P14leaf))))) (glue31 (glue32 (glue33 (P15leaf) (glue35 (P16leaf) (P17leaf))) (glue38 (glue39 (P18leaf) (P19leaf)) (glue42 (P20leaf) (P21leaf)))) (glue45 (glue46 (glue47 (P22leaf) (P23leaf)) (glue50 (P24leaf) (glue52 (P25leaf) (P26leaf)))) (glue55 (glue56 (P27leaf) (P28leaf)) (glue59 (P29leaf) (P30leaf)))))) (glue62 (glue63 (glue64 (glue65 (glue66 (P31leaf) (P32leaf)) (glue69 (P33leaf) (P34leaf))) (glue72 (P35leaf) (glue74 (P36leaf) (P37leaf)))) (glue77 (glue78 (glue79 (P38leaf) (P39leaf)) (glue82 (glue83 (P40leaf) (P41leaf)) (P42leaf))) (glue87 (P43leaf) (glue89 (P44leaf) (P45leaf))))) (glue92 (glue93 (glue94 (P46leaf) (glue96 (P47leaf) (P48leaf))) (glue99 (glue100 (P49leaf) (P50leaf)) (glue103 (P51leaf) (glue105 (P52leaf) (P53leaf))))) (glue108 (glue109 (glue110 (glue111 (P54leaf) (P55leaf)) (P56leaf)) (glue115 (P57leaf) (P58leaf))) (glue118 (glue119 (glue120 (P59leaf) (P60leaf)) (P61leaf)) (glue124 (P62leaf) (P63leaf))))))

#print axioms cell4_root

/-- **The tree in the bank-reduction `hcell` shape** (the same literals). -/
theorem cell4_hcell  : ∀ x : Fin 3 → ℝ,
    x 0 ∈ Set.Icc (((40401 : ℝ) / 10000)) (((94638251129 : ℝ) / 20000000000)) ∧
    x 1 ∈ Set.Icc ((4 : ℝ)) (((1611020132059 : ℝ) / 320000000000)) ∧
    x 2 ∈ Set.Icc (((402755033013 : ℝ) / 80000000000)) (((485510066029 : ℝ) / 80000000000)) →
    0 < f263 x := by
  intro x hx
  refine cell4_root  x ?_
  intro k
  fin_cases k
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2

#print axioms cell4_hcell


end Wt0Sib.C4
end Kepler.Text.TaylorSecond
