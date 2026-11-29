/-
wt0 sibling-cell glue (prep-QZECFIC wt0,2) — lane `wt0-cells7-r1-w1`.

Each glue node is one 1-D split of the reconstructed bisection tree: the
parent box is the union of the two children boxes, so the parent's
`f263`-positivity follows from the children's.  No arithmetic.
-/
import Kepler.Text.TaylorSecond.Wt0W.Cell2Passes1
import Kepler.Text.TaylorSecond.Wt0W.Cell2Passes2
import Kepler.Text.TaylorSecond.Wt0W.Cell2Passes3

namespace Kepler.Text.TaylorSecond
namespace Wt0Sib.C2

open Kepler.Text
open HOL2
open Wt0Jet
open NLI2
open Wt0GI
open Wt0GILeaf
open Wt0Cell

set_option autoImplicit false


/-- glue `4` (axis x5): box of `5` ∪ box of `6`. -/
noncomputable def G4Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G4Hi : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((423443791267 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G4Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G4Lo k) (G4Hi k)}

theorem glue4
    (h1 : ∀ x ∈ P0Box, 0 < f263 x)
    (h2 : ∀ x ∈ P1Box, 0 < f263 x) :
    ∀ x ∈ G4Box, 0 < f263 x := by
  intro x hx
  simp only [G4Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((20654970607 : ℝ) / 4000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G4Lo, G4Hi, P0LoR, P0HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((20654970607 : ℝ) / 4000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G4Lo, G4Hi, P1LoR, P1HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `8` (axis x5): box of `9` ∪ box of `10`. -/
noncomputable def G8Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((423443791267 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G8Hi : Fin 3 → ℝ := ![((1316008735029 : ℝ) / 320000000000), ((444132549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G8Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G8Lo k) (G8Hi k)}

theorem glue8
    (h1 : ∀ x ∈ P2Box, 0 < f263 x)
    (h2 : ∀ x ∈ P3Box, 0 < f263 x) :
    ∀ x ∈ G8Box, 0 < f263 x := by
  intro x hx
  simp only [G8Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((216894085197 : ℝ) / 40000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G8Lo, G8Hi, P2LoR, P2HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((216894085197 : ℝ) / 40000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G8Lo, G8Hi, P3LoR, P3HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `11` (axis x5): box of `12` ∪ box of `13`. -/
noncomputable def G11Lo : Fin 3 → ℝ := ![((1316008735029 : ℝ) / 320000000000), ((423443791267 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G11Hi : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G11Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G11Lo k) (G11Hi k)}

theorem glue11
    (h1 : ∀ x ∈ P4Box, 0 < f263 x)
    (h2 : ∀ x ∈ P5Box, 0 < f263 x) :
    ∀ x ∈ G11Box, 0 < f263 x := by
  intro x hx
  simp only [G11Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((216894085197 : ℝ) / 40000000000)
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
    have hc' : ((216894085197 : ℝ) / 40000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G11Lo, G11Hi, P5LoR, P5HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `7` (axis x4): box of `8` ∪ box of `11`. -/
noncomputable def G7Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((423443791267 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G7Hi : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G7Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G7Lo k) (G7Hi k)}

theorem glue7
    (h1 : ∀ x ∈ G8Box, 0 < f263 x)
    (h2 : ∀ x ∈ G11Box, 0 < f263 x) :
    ∀ x ∈ G7Box, 0 < f263 x := by
  intro x hx
  simp only [G7Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1316008735029 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G7Lo, G7Hi, G8Lo, G8Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1316008735029 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G7Lo, G7Hi, G11Lo, G11Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `3` (axis x5): box of `4` ∪ box of `7`. -/
noncomputable def G3Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G3Hi : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G3Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G3Lo k) (G3Hi k)}

theorem glue3
    (h1 : ∀ x ∈ G4Box, 0 < f263 x)
    (h2 : ∀ x ∈ G7Box, 0 < f263 x) :
    ∀ x ∈ G3Box, 0 < f263 x := by
  intro x hx
  simp only [G3Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((423443791267 : ℝ) / 80000000000)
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
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G3Lo, G3Hi, G7Lo, G7Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `16` (axis x4): box of `17` ∪ box of `18`. -/
noncomputable def G16Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((444132549521 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G16Hi : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((56809616081 : ℝ) / 10000000000), ((272551006603 : ℝ) / 64000000000)]
def G16Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G16Lo k) (G16Hi k)}

theorem glue16
    (h1 : ∀ x ∈ P6Box, 0 < f263 x)
    (h2 : ∀ x ∈ P7Box, 0 < f263 x) :
    ∀ x ∈ G16Box, 0 < f263 x := by
  intro x hx
  simp only [G16Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1316008735029 : ℝ) / 320000000000)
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
    have hc' : ((1316008735029 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G16Lo, G16Hi, P7LoR, P7HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `19` (axis x6): box of `20` ∪ box of `21`. -/
noncomputable def G19Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((56809616081 : ℝ) / 10000000000), (4 : ℝ)]
noncomputable def G19Hi : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((18592852311 : ℝ) / 3200000000), ((272551006603 : ℝ) / 64000000000)]
def G19Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G19Lo k) (G19Hi k)}

theorem glue19
    (h1 : ∀ x ∈ P8Box, 0 < f263 x)
    (h2 : ∀ x ∈ P9Box, 0 < f263 x) :
    ∀ x ∈ G19Box, 0 < f263 x := by
  intro x hx
  simp only [G19Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G19Lo, G19Hi, P8LoR, P8HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G19Lo, G19Hi, P9LoR, P9HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `15` (axis x5): box of `16` ∪ box of `19`. -/
noncomputable def G15Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((444132549521 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G15Hi : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((18592852311 : ℝ) / 3200000000), ((272551006603 : ℝ) / 64000000000)]
def G15Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G15Lo k) (G15Hi k)}

theorem glue15
    (h1 : ∀ x ∈ G16Box, 0 < f263 x)
    (h2 : ∀ x ∈ G19Box, 0 < f263 x) :
    ∀ x ∈ G15Box, 0 < f263 x := by
  intro x hx
  simp only [G15Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((56809616081 : ℝ) / 10000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G15Lo, G15Hi, G16Lo, G16Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((56809616081 : ℝ) / 10000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G15Lo, G15Hi, G19Lo, G19Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `23` (axis x6): box of `24` ∪ box of `25`. -/
noncomputable def G23Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((18592852311 : ℝ) / 3200000000), (4 : ℝ)]
noncomputable def G23Hi : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((237582843451 : ℝ) / 40000000000), ((272551006603 : ℝ) / 64000000000)]
def G23Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G23Lo k) (G23Hi k)}

theorem glue23
    (h1 : ∀ x ∈ P10Box, 0 < f263 x)
    (h2 : ∀ x ∈ P11Box, 0 < f263 x) :
    ∀ x ∈ G23Box, 0 < f263 x := by
  intro x hx
  simp only [G23Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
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
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G23Lo, G23Hi, P11LoR, P11HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `26` (axis x6): box of `27` ∪ box of `28`. -/
noncomputable def G26Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((237582843451 : ℝ) / 40000000000), (4 : ℝ)]
noncomputable def G26Hi : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G26Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G26Lo k) (G26Hi k)}

theorem glue26
    (h1 : ∀ x ∈ P12Box, 0 < f263 x)
    (h2 : ∀ x ∈ P13Box, 0 < f263 x) :
    ∀ x ∈ G26Box, 0 < f263 x := by
  intro x hx
  simp only [G26Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G26Lo, G26Hi, P12LoR, P12HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G26Lo, G26Hi, P13LoR, P13HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `22` (axis x5): box of `23` ∪ box of `26`. -/
noncomputable def G22Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((18592852311 : ℝ) / 3200000000), (4 : ℝ)]
noncomputable def G22Hi : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G22Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G22Lo k) (G22Hi k)}

theorem glue22
    (h1 : ∀ x ∈ G23Box, 0 < f263 x)
    (h2 : ∀ x ∈ G26Box, 0 < f263 x) :
    ∀ x ∈ G22Box, 0 < f263 x := by
  intro x hx
  simp only [G22Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((237582843451 : ℝ) / 40000000000)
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
    have hc' : ((237582843451 : ℝ) / 40000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G22Lo, G22Hi, G26Lo, G26Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `14` (axis x5): box of `15` ∪ box of `22`. -/
noncomputable def G14Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((444132549521 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G14Hi : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G14Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G14Lo k) (G14Hi k)}

theorem glue14
    (h1 : ∀ x ∈ G15Box, 0 < f263 x)
    (h2 : ∀ x ∈ G22Box, 0 < f263 x) :
    ∀ x ∈ G14Box, 0 < f263 x := by
  intro x hx
  simp only [G14Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G14Lo, G14Hi, G15Lo, G15Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G14Lo, G14Hi, G22Lo, G22Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `2` (axis x5): box of `3` ∪ box of `14`. -/
noncomputable def G2Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G2Hi : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G2Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G2Lo k) (G2Hi k)}

theorem glue2
    (h1 : ∀ x ∈ G3Box, 0 < f263 x)
    (h2 : ∀ x ∈ G14Box, 0 < f263 x) :
    ∀ x ∈ G2Box, 0 < f263 x := by
  intro x hx
  simp only [G2Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((444132549521 : ℝ) / 80000000000)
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
    have hc' : ((444132549521 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G2Lo, G2Hi, G14Lo, G14Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `33` (axis x5): box of `34` ∪ box of `35`. -/
noncomputable def G33Lo : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((423443791267 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G33Hi : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((56809616081 : ℝ) / 10000000000), ((272551006603 : ℝ) / 64000000000)]
def G33Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G33Lo k) (G33Hi k)}

theorem glue33
    (h1 : ∀ x ∈ P15Box, 0 < f263 x)
    (h2 : ∀ x ∈ P16Box, 0 < f263 x) :
    ∀ x ∈ G33Box, 0 < f263 x := by
  intro x hx
  simp only [G33Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((444132549521 : ℝ) / 80000000000)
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
    have hc' : ((444132549521 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G33Lo, G33Hi, P16LoR, P16HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `31` (axis x5): box of `32` ∪ box of `33`. -/
noncomputable def G31Lo : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G31Hi : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((56809616081 : ℝ) / 10000000000), ((272551006603 : ℝ) / 64000000000)]
def G31Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G31Lo k) (G31Hi k)}

theorem glue31
    (h1 : ∀ x ∈ P14Box, 0 < f263 x)
    (h2 : ∀ x ∈ G33Box, 0 < f263 x) :
    ∀ x ∈ G31Box, 0 < f263 x := by
  intro x hx
  simp only [G31Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((423443791267 : ℝ) / 80000000000)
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
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G31Lo, G31Hi, G33Lo, G33Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `38` (axis x5): box of `39` ∪ box of `40`. -/
noncomputable def G38Lo : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((18592852311 : ℝ) / 3200000000), (4 : ℝ)]
noncomputable def G38Hi : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G38Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G38Lo k) (G38Hi k)}

theorem glue38
    (h1 : ∀ x ∈ P18Box, 0 < f263 x)
    (h2 : ∀ x ∈ P19Box, 0 < f263 x) :
    ∀ x ∈ G38Box, 0 < f263 x := by
  intro x hx
  simp only [G38Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((237582843451 : ℝ) / 40000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G38Lo, G38Hi, P18LoR, P18HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((237582843451 : ℝ) / 40000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G38Lo, G38Hi, P19LoR, P19HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `36` (axis x5): box of `37` ∪ box of `38`. -/
noncomputable def G36Lo : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((56809616081 : ℝ) / 10000000000), (4 : ℝ)]
noncomputable def G36Hi : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G36Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G36Lo k) (G36Hi k)}

theorem glue36
    (h1 : ∀ x ∈ P17Box, 0 < f263 x)
    (h2 : ∀ x ∈ G38Box, 0 < f263 x) :
    ∀ x ∈ G36Box, 0 < f263 x := by
  intro x hx
  simp only [G36Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G36Lo, G36Hi, P17LoR, P17HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G36Lo, G36Hi, G38Lo, G38Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `30` (axis x5): box of `31` ∪ box of `36`. -/
noncomputable def G30Lo : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G30Hi : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G30Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G30Lo k) (G30Hi k)}

theorem glue30
    (h1 : ∀ x ∈ G31Box, 0 < f263 x)
    (h2 : ∀ x ∈ G36Box, 0 < f263 x) :
    ∀ x ∈ G30Box, 0 < f263 x := by
  intro x hx
  simp only [G30Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((56809616081 : ℝ) / 10000000000)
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
    have hc' : ((56809616081 : ℝ) / 10000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G30Lo, G30Hi, G36Lo, G36Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `43` (axis x5): box of `44` ∪ box of `45`. -/
noncomputable def G43Lo : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G43Hi : Fin 3 → ℝ := ![((715946205087 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G43Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G43Lo k) (G43Hi k)}

theorem glue43
    (h1 : ∀ x ∈ P20Box, 0 < f263 x)
    (h2 : ∀ x ∈ P21Box, 0 < f263 x) :
    ∀ x ∈ G43Box, 0 < f263 x := by
  intro x hx
  simp only [G43Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((423443791267 : ℝ) / 80000000000)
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
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G43Lo, G43Hi, P21LoR, P21HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `48` (axis x5): box of `49` ∪ box of `50`. -/
noncomputable def G48Lo : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((18592852311 : ℝ) / 3200000000), (4 : ℝ)]
noncomputable def G48Hi : Fin 3 → ℝ := ![((715946205087 : ℝ) / 160000000000), ((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G48Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G48Lo k) (G48Hi k)}

theorem glue48
    (h1 : ∀ x ∈ P23Box, 0 < f263 x)
    (h2 : ∀ x ∈ P24Box, 0 < f263 x) :
    ∀ x ∈ G48Box, 0 < f263 x := by
  intro x hx
  simp only [G48Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((237582843451 : ℝ) / 40000000000)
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
    have hc' : ((237582843451 : ℝ) / 40000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G48Lo, G48Hi, P24LoR, P24HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `46` (axis x5): box of `47` ∪ box of `48`. -/
noncomputable def G46Lo : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G46Hi : Fin 3 → ℝ := ![((715946205087 : ℝ) / 160000000000), ((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G46Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G46Lo k) (G46Hi k)}

theorem glue46
    (h1 : ∀ x ∈ P22Box, 0 < f263 x)
    (h2 : ∀ x ∈ G48Box, 0 < f263 x) :
    ∀ x ∈ G46Box, 0 < f263 x := by
  intro x hx
  simp only [G46Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((18592852311 : ℝ) / 3200000000)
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
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G46Lo, G46Hi, G48Lo, G48Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `42` (axis x5): box of `43` ∪ box of `46`. -/
noncomputable def G42Lo : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G42Hi : Fin 3 → ℝ := ![((715946205087 : ℝ) / 160000000000), ((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G42Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G42Lo k) (G42Hi k)}

theorem glue42
    (h1 : ∀ x ∈ G43Box, 0 < f263 x)
    (h2 : ∀ x ∈ G46Box, 0 < f263 x) :
    ∀ x ∈ G42Box, 0 < f263 x := by
  intro x hx
  simp only [G42Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((444132549521 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G42Lo, G42Hi, G43Lo, G43Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((444132549521 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G42Lo, G42Hi, G46Lo, G46Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `52` (axis x5): box of `53` ∪ box of `54`. -/
noncomputable def G52Lo : Fin 3 → ℝ := ![((715946205087 : ℝ) / 160000000000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G52Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((444132549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G52Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G52Lo k) (G52Hi k)}

theorem glue52
    (h1 : ∀ x ∈ P25Box, 0 < f263 x)
    (h2 : ∀ x ∈ P26Box, 0 < f263 x) :
    ∀ x ∈ G52Box, 0 < f263 x := by
  intro x hx
  simp only [G52Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((423443791267 : ℝ) / 80000000000)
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
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G52Lo, G52Hi, P26LoR, P26HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `55` (axis x5): box of `56` ∪ box of `57`. -/
noncomputable def G55Lo : Fin 3 → ℝ := ![((715946205087 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G55Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G55Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G55Lo k) (G55Hi k)}

theorem glue55
    (h1 : ∀ x ∈ P27Box, 0 < f263 x)
    (h2 : ∀ x ∈ P28Box, 0 < f263 x) :
    ∀ x ∈ G55Box, 0 < f263 x := by
  intro x hx
  simp only [G55Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((18592852311 : ℝ) / 3200000000)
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
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G55Lo, G55Hi, P28LoR, P28HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `51` (axis x5): box of `52` ∪ box of `55`. -/
noncomputable def G51Lo : Fin 3 → ℝ := ![((715946205087 : ℝ) / 160000000000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G51Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G51Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G51Lo k) (G51Hi k)}

theorem glue51
    (h1 : ∀ x ∈ G52Box, 0 < f263 x)
    (h2 : ∀ x ∈ G55Box, 0 < f263 x) :
    ∀ x ∈ G51Box, 0 < f263 x := by
  intro x hx
  simp only [G51Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((444132549521 : ℝ) / 80000000000)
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
    have hc' : ((444132549521 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G51Lo, G51Hi, G55Lo, G55Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `41` (axis x4): box of `42` ∪ box of `51`. -/
noncomputable def G41Lo : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G41Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G41Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G41Lo k) (G41Hi k)}

theorem glue41
    (h1 : ∀ x ∈ G42Box, 0 < f263 x)
    (h2 : ∀ x ∈ G51Box, 0 < f263 x) :
    ∀ x ∈ G41Box, 0 < f263 x := by
  intro x hx
  simp only [G41Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((715946205087 : ℝ) / 160000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G41Lo, G41Hi, G42Lo, G42Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((715946205087 : ℝ) / 160000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G41Lo, G41Hi, G51Lo, G51Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `29` (axis x4): box of `30` ∪ box of `41`. -/
noncomputable def G29Lo : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G29Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G29Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G29Lo k) (G29Hi k)}

theorem glue29
    (h1 : ∀ x ∈ G30Box, 0 < f263 x)
    (h2 : ∀ x ∈ G41Box, 0 < f263 x) :
    ∀ x ∈ G29Box, 0 < f263 x := by
  intro x hx
  simp only [G29Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((346384735029 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G29Lo, G29Hi, G30Lo, G30Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((346384735029 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G29Lo, G29Hi, G41Lo, G41Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `1` (axis x4): box of `2` ∪ box of `29`. -/
noncomputable def G1Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G1Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((485510066029 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
def G1Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G1Lo k) (G1Hi k)}

theorem glue1
    (h1 : ∀ x ∈ G2Box, 0 < f263 x)
    (h2 : ∀ x ∈ G29Box, 0 < f263 x) :
    ∀ x ∈ G1Box, 0 < f263 x := by
  intro x hx
  simp only [G1Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((669592735029 : ℝ) / 160000000000)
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
    have hc' : ((669592735029 : ℝ) / 160000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G1Lo, G1Hi, G29Lo, G29Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `62` (axis x4): box of `63` ∪ box of `64`. -/
noncomputable def G62Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G62Hi : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((423443791267 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
def G62Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G62Lo k) (G62Hi k)}

theorem glue62
    (h1 : ∀ x ∈ P29Box, 0 < f263 x)
    (h2 : ∀ x ∈ P30Box, 0 < f263 x) :
    ∀ x ∈ G62Box, 0 < f263 x := by
  intro x hx
  simp only [G62Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((669592735029 : ℝ) / 160000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G62Lo, G62Hi, P29LoR, P29HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((669592735029 : ℝ) / 160000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G62Lo, G62Hi, P30LoR, P30HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `65` (axis x6): box of `66` ∪ box of `67`. -/
noncomputable def G65Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G65Hi : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((423443791267 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G65Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G65Lo k) (G65Hi k)}

theorem glue65
    (h1 : ∀ x ∈ P31Box, 0 < f263 x)
    (h2 : ∀ x ∈ P32Box, 0 < f263 x) :
    ∀ x ∈ G65Box, 0 < f263 x := by
  intro x hx
  simp only [G65Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G65Lo, G65Hi, P31LoR, P31HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G65Lo, G65Hi, P32LoR, P32HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `61` (axis x6): box of `62` ∪ box of `65`. -/
noncomputable def G61Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G61Hi : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((423443791267 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G61Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G61Lo k) (G61Hi k)}

theorem glue61
    (h1 : ∀ x ∈ G62Box, 0 < f263 x)
    (h2 : ∀ x ∈ G65Box, 0 < f263 x) :
    ∀ x ∈ G61Box, 0 < f263 x := by
  intro x hx
  simp only [G61Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G61Lo, G61Hi, G65Lo, G65Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `70` (axis x6): box of `71` ∪ box of `72`. -/
noncomputable def G70Lo : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G70Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((423443791267 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G70Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G70Lo k) (G70Hi k)}

theorem glue70
    (h1 : ∀ x ∈ P34Box, 0 < f263 x)
    (h2 : ∀ x ∈ P35Box, 0 < f263 x) :
    ∀ x ∈ G70Box, 0 < f263 x := by
  intro x hx
  simp only [G70Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G70Lo, G70Hi, P34LoR, P34HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G70Lo, G70Hi, P35LoR, P35HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `68` (axis x6): box of `69` ∪ box of `70`. -/
noncomputable def G68Lo : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((402755033013 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G68Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((423443791267 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G68Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G68Lo k) (G68Hi k)}

theorem glue68
    (h1 : ∀ x ∈ P33Box, 0 < f263 x)
    (h2 : ∀ x ∈ G70Box, 0 < f263 x) :
    ∀ x ∈ G68Box, 0 < f263 x := by
  intro x hx
  simp only [G68Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G68Lo, G68Hi, G70Lo, G70Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `60` (axis x4): box of `61` ∪ box of `68`. -/
noncomputable def G60Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G60Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((423443791267 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G60Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G60Lo k) (G60Hi k)}

theorem glue60
    (h1 : ∀ x ∈ G61Box, 0 < f263 x)
    (h2 : ∀ x ∈ G68Box, 0 < f263 x) :
    ∀ x ∈ G60Box, 0 < f263 x := by
  intro x hx
  simp only [G60Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((346384735029 : ℝ) / 80000000000)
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
    have hc' : ((346384735029 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G60Lo, G60Hi, G68Lo, G68Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `75` (axis x4): box of `76` ∪ box of `77`. -/
noncomputable def G75Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((423443791267 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G75Hi : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
def G75Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G75Lo k) (G75Hi k)}

theorem glue75
    (h1 : ∀ x ∈ P36Box, 0 < f263 x)
    (h2 : ∀ x ∈ P37Box, 0 < f263 x) :
    ∀ x ∈ G75Box, 0 < f263 x := by
  intro x hx
  simp only [G75Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((669592735029 : ℝ) / 160000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G75Lo, G75Hi, P36LoR, P36HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((669592735029 : ℝ) / 160000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G75Lo, G75Hi, P37LoR, P37HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `78` (axis x6): box of `79` ∪ box of `80`. -/
noncomputable def G78Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((423443791267 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G78Hi : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G78Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G78Lo k) (G78Hi k)}

theorem glue78
    (h1 : ∀ x ∈ P38Box, 0 < f263 x)
    (h2 : ∀ x ∈ P39Box, 0 < f263 x) :
    ∀ x ∈ G78Box, 0 < f263 x := by
  intro x hx
  simp only [G78Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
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
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G78Lo, G78Hi, P39LoR, P39HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `74` (axis x6): box of `75` ∪ box of `78`. -/
noncomputable def G74Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((423443791267 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G74Hi : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G74Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G74Lo k) (G74Hi k)}

theorem glue74
    (h1 : ∀ x ∈ G75Box, 0 < f263 x)
    (h2 : ∀ x ∈ G78Box, 0 < f263 x) :
    ∀ x ∈ G74Box, 0 < f263 x := by
  intro x hx
  simp only [G74Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G74Lo, G74Hi, G75Lo, G75Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G74Lo, G74Hi, G78Lo, G78Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `83` (axis x6): box of `84` ∪ box of `85`. -/
noncomputable def G83Lo : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((423443791267 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G83Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((444132549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G83Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G83Lo k) (G83Hi k)}

theorem glue83
    (h1 : ∀ x ∈ P41Box, 0 < f263 x)
    (h2 : ∀ x ∈ P42Box, 0 < f263 x) :
    ∀ x ∈ G83Box, 0 < f263 x := by
  intro x hx
  simp only [G83Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G83Lo, G83Hi, P41LoR, P41HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G83Lo, G83Hi, P42LoR, P42HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `81` (axis x6): box of `82` ∪ box of `83`. -/
noncomputable def G81Lo : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((423443791267 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G81Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((444132549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G81Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G81Lo k) (G81Hi k)}

theorem glue81
    (h1 : ∀ x ∈ P40Box, 0 < f263 x)
    (h2 : ∀ x ∈ G83Box, 0 < f263 x) :
    ∀ x ∈ G81Box, 0 < f263 x := by
  intro x hx
  simp only [G81Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G81Lo, G81Hi, G83Lo, G83Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `73` (axis x4): box of `74` ∪ box of `81`. -/
noncomputable def G73Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((423443791267 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G73Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((444132549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G73Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G73Lo k) (G73Hi k)}

theorem glue73
    (h1 : ∀ x ∈ G74Box, 0 < f263 x)
    (h2 : ∀ x ∈ G81Box, 0 < f263 x) :
    ∀ x ∈ G73Box, 0 < f263 x := by
  intro x hx
  simp only [G73Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((346384735029 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G73Lo, G73Hi, G74Lo, G74Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((346384735029 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G73Lo, G73Hi, G81Lo, G81Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `59` (axis x5): box of `60` ∪ box of `73`. -/
noncomputable def G59Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G59Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((444132549521 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G59Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G59Lo k) (G59Hi k)}

theorem glue59
    (h1 : ∀ x ∈ G60Box, 0 < f263 x)
    (h2 : ∀ x ∈ G73Box, 0 < f263 x) :
    ∀ x ∈ G59Box, 0 < f263 x := by
  intro x hx
  simp only [G59Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((423443791267 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G59Lo, G59Hi, G60Lo, G60Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((423443791267 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G59Lo, G59Hi, G73Lo, G73Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `90` (axis x5): box of `91` ∪ box of `92`. -/
noncomputable def G90Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((18592852311 : ℝ) / 3200000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G90Hi : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
def G90Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G90Lo k) (G90Hi k)}

theorem glue90
    (h1 : ∀ x ∈ P44Box, 0 < f263 x)
    (h2 : ∀ x ∈ P45Box, 0 < f263 x) :
    ∀ x ∈ G90Box, 0 < f263 x := by
  intro x hx
  simp only [G90Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((237582843451 : ℝ) / 40000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G90Lo, G90Hi, P44LoR, P44HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((237582843451 : ℝ) / 40000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G90Lo, G90Hi, P45LoR, P45HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `88` (axis x5): box of `89` ∪ box of `90`. -/
noncomputable def G88Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((444132549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G88Hi : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
def G88Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G88Lo k) (G88Hi k)}

theorem glue88
    (h1 : ∀ x ∈ P43Box, 0 < f263 x)
    (h2 : ∀ x ∈ G90Box, 0 < f263 x) :
    ∀ x ∈ G88Box, 0 < f263 x := by
  intro x hx
  simp only [G88Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((18592852311 : ℝ) / 3200000000)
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
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G88Lo, G88Hi, G90Lo, G90Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `94` (axis x5): box of `95` ∪ box of `96`. -/
noncomputable def G94Lo : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G94Hi : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
def G94Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G94Lo k) (G94Hi k)}

theorem glue94
    (h1 : ∀ x ∈ P46Box, 0 < f263 x)
    (h2 : ∀ x ∈ P47Box, 0 < f263 x) :
    ∀ x ∈ G94Box, 0 < f263 x := by
  intro x hx
  simp only [G94Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((18592852311 : ℝ) / 3200000000)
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
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G94Lo, G94Hi, P47LoR, P47HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `99` (axis x4): box of `100` ∪ box of `101`. -/
noncomputable def G99Lo : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((18592852311 : ℝ) / 3200000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G99Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
def G99Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G99Lo k) (G99Hi k)}

theorem glue99
    (h1 : ∀ x ∈ P49Box, 0 < f263 x)
    (h2 : ∀ x ∈ P50Box, 0 < f263 x) :
    ∀ x ∈ G99Box, 0 < f263 x := by
  intro x hx
  simp only [G99Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((715946205087 : ℝ) / 160000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G99Lo, G99Hi, P49LoR, P49HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((715946205087 : ℝ) / 160000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G99Lo, G99Hi, P50LoR, P50HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `97` (axis x5): box of `98` ∪ box of `99`. -/
noncomputable def G97Lo : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G97Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
def G97Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G97Lo k) (G97Hi k)}

theorem glue97
    (h1 : ∀ x ∈ P48Box, 0 < f263 x)
    (h2 : ∀ x ∈ G99Box, 0 < f263 x) :
    ∀ x ∈ G97Box, 0 < f263 x := by
  intro x hx
  simp only [G97Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G97Lo, G97Hi, P48LoR, P48HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G97Lo, G97Hi, G99Lo, G99Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `93` (axis x4): box of `94` ∪ box of `97`. -/
noncomputable def G93Lo : Fin 3 → ℝ := ![((669592735029 : ℝ) / 160000000000), ((444132549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G93Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
def G93Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G93Lo k) (G93Hi k)}

theorem glue93
    (h1 : ∀ x ∈ G94Box, 0 < f263 x)
    (h2 : ∀ x ∈ G97Box, 0 < f263 x) :
    ∀ x ∈ G93Box, 0 < f263 x := by
  intro x hx
  simp only [G93Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((346384735029 : ℝ) / 80000000000)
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
    have hc' : ((346384735029 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G93Lo, G93Hi, G97Lo, G97Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `87` (axis x4): box of `88` ∪ box of `93`. -/
noncomputable def G87Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((444132549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G87Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((485510066029 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
def G87Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G87Lo k) (G87Hi k)}

theorem glue87
    (h1 : ∀ x ∈ G88Box, 0 < f263 x)
    (h2 : ∀ x ∈ G93Box, 0 < f263 x) :
    ∀ x ∈ G87Box, 0 < f263 x := by
  intro x hx
  simp only [G87Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((669592735029 : ℝ) / 160000000000)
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
    have hc' : ((669592735029 : ℝ) / 160000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G87Lo, G87Hi, G93Lo, G93Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `104` (axis x6): box of `105` ∪ box of `106`. -/
noncomputable def G104Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((444132549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G104Hi : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((18592852311 : ℝ) / 3200000000), ((1611020132059 : ℝ) / 320000000000)]
def G104Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G104Lo k) (G104Hi k)}

theorem glue104
    (h1 : ∀ x ∈ P51Box, 0 < f263 x)
    (h2 : ∀ x ∈ P52Box, 0 < f263 x) :
    ∀ x ∈ G104Box, 0 < f263 x := by
  intro x hx
  simp only [G104Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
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
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G104Lo, G104Hi, P52LoR, P52HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `108` (axis x4): box of `109` ∪ box of `110`. -/
noncomputable def G108Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((18592852311 : ℝ) / 3200000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G108Hi : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((3056530198089 : ℝ) / 640000000000)]
def G108Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G108Lo k) (G108Hi k)}

theorem glue108
    (h1 : ∀ x ∈ P53Box, 0 < f263 x)
    (h2 : ∀ x ∈ P54Box, 0 < f263 x) :
    ∀ x ∈ G108Box, 0 < f263 x := by
  intro x hx
  simp only [G108Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((669592735029 : ℝ) / 160000000000)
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
    have hc' : ((669592735029 : ℝ) / 160000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G108Lo, G108Hi, P54LoR, P54HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `107` (axis x6): box of `108` ∪ box of `111`. -/
noncomputable def G107Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((18592852311 : ℝ) / 3200000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G107Hi : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G107Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G107Lo k) (G107Hi k)}

theorem glue107
    (h1 : ∀ x ∈ G108Box, 0 < f263 x)
    (h2 : ∀ x ∈ P55Box, 0 < f263 x) :
    ∀ x ∈ G107Box, 0 < f263 x := by
  intro x hx
  simp only [G107Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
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
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G107Lo, G107Hi, P55LoR, P55HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `103` (axis x5): box of `104` ∪ box of `107`. -/
noncomputable def G103Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((444132549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G103Hi : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G103Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G103Lo k) (G103Hi k)}

theorem glue103
    (h1 : ∀ x ∈ G104Box, 0 < f263 x)
    (h2 : ∀ x ∈ G107Box, 0 < f263 x) :
    ∀ x ∈ G103Box, 0 < f263 x := by
  intro x hx
  simp only [G103Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G103Lo, G103Hi, G104Lo, G104Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G103Lo, G103Hi, G107Lo, G107Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `113` (axis x6): box of `114` ∪ box of `115`. -/
noncomputable def G113Lo : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G113Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((18592852311 : ℝ) / 3200000000), ((1611020132059 : ℝ) / 320000000000)]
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


/-- glue `116` (axis x6): box of `117` ∪ box of `118`. -/
noncomputable def G116Lo : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((18592852311 : ℝ) / 3200000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G116Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G116Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G116Lo k) (G116Hi k)}

theorem glue116
    (h1 : ∀ x ∈ P58Box, 0 < f263 x)
    (h2 : ∀ x ∈ P59Box, 0 < f263 x) :
    ∀ x ∈ G116Box, 0 < f263 x := by
  intro x hx
  simp only [G116Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G116Lo, G116Hi, P58LoR, P58HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G116Lo, G116Hi, P59LoR, P59HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `112` (axis x5): box of `113` ∪ box of `116`. -/
noncomputable def G112Lo : Fin 3 → ℝ := ![((346384735029 : ℝ) / 80000000000), ((444132549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G112Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G112Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G112Lo k) (G112Hi k)}

theorem glue112
    (h1 : ∀ x ∈ G113Box, 0 < f263 x)
    (h2 : ∀ x ∈ G116Box, 0 < f263 x) :
    ∀ x ∈ G112Box, 0 < f263 x := by
  intro x hx
  simp only [G112Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((18592852311 : ℝ) / 3200000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G112Lo, G112Hi, G113Lo, G113Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((18592852311 : ℝ) / 3200000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G112Lo, G112Hi, G116Lo, G116Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `102` (axis x4): box of `103` ∪ box of `112`. -/
noncomputable def G102Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((444132549521 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G102Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G102Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G102Lo k) (G102Hi k)}

theorem glue102
    (h1 : ∀ x ∈ G103Box, 0 < f263 x)
    (h2 : ∀ x ∈ G112Box, 0 < f263 x) :
    ∀ x ∈ G102Box, 0 < f263 x := by
  intro x hx
  simp only [G102Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((346384735029 : ℝ) / 80000000000)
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
    have hc' : ((346384735029 : ℝ) / 80000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G102Lo, G102Hi, G112Lo, G112Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `86` (axis x6): box of `87` ∪ box of `102`. -/
noncomputable def G86Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((444132549521 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G86Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G86Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G86Lo k) (G86Hi k)}

theorem glue86
    (h1 : ∀ x ∈ G87Box, 0 < f263 x)
    (h2 : ∀ x ∈ G102Box, 0 < f263 x) :
    ∀ x ∈ G86Box, 0 < f263 x := by
  intro x hx
  simp only [G86Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G86Lo, G86Hi, G102Lo, G102Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `58` (axis x5): box of `59` ∪ box of `86`. -/
noncomputable def G58Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G58Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G58Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G58Lo k) (G58Hi k)}

theorem glue58
    (h1 : ∀ x ∈ G59Box, 0 < f263 x)
    (h2 : ∀ x ∈ G86Box, 0 < f263 x) :
    ∀ x ∈ G58Box, 0 < f263 x := by
  intro x hx
  simp only [G58Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((444132549521 : ℝ) / 80000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G58Lo, G58Hi, G59Lo, G59Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((444132549521 : ℝ) / 80000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G58Lo, G58Hi, G86Lo, G86Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `0` (axis x6): box of `1` ∪ box of `58`. -/
noncomputable def G0Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((402755033013 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G0Hi : Fin 3 → ℝ := ![((184780735029 : ℝ) / 40000000000), ((485510066029 : ℝ) / 80000000000), ((1611020132059 : ℝ) / 320000000000)]
def G0Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G0Lo k) (G0Hi k)}

theorem glue0
    (h1 : ∀ x ∈ G1Box, 0 < f263 x)
    (h2 : ∀ x ∈ G58Box, 0 < f263 x) :
    ∀ x ∈ G0Box, 0 < f263 x := by
  intro x hx
  simp only [G0Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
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
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G0Lo, G0Hi, G58Lo, G58Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- **The whole tree**: `0 < f263` on the cell root box
(60 pass leaves + 59 glue, applied bottom-up). -/
theorem cell2_root  : ∀ x ∈ G0Box, 0 < f263 x :=
  glue0 (glue1 (glue2 (glue3 (glue4 (P0leaf) (P1leaf)) (glue7 (glue8 (P2leaf) (P3leaf)) (glue11 (P4leaf) (P5leaf)))) (glue14 (glue15 (glue16 (P6leaf) (P7leaf)) (glue19 (P8leaf) (P9leaf))) (glue22 (glue23 (P10leaf) (P11leaf)) (glue26 (P12leaf) (P13leaf))))) (glue29 (glue30 (glue31 (P14leaf) (glue33 (P15leaf) (P16leaf))) (glue36 (P17leaf) (glue38 (P18leaf) (P19leaf)))) (glue41 (glue42 (glue43 (P20leaf) (P21leaf)) (glue46 (P22leaf) (glue48 (P23leaf) (P24leaf)))) (glue51 (glue52 (P25leaf) (P26leaf)) (glue55 (P27leaf) (P28leaf)))))) (glue58 (glue59 (glue60 (glue61 (glue62 (P29leaf) (P30leaf)) (glue65 (P31leaf) (P32leaf))) (glue68 (P33leaf) (glue70 (P34leaf) (P35leaf)))) (glue73 (glue74 (glue75 (P36leaf) (P37leaf)) (glue78 (P38leaf) (P39leaf))) (glue81 (P40leaf) (glue83 (P41leaf) (P42leaf))))) (glue86 (glue87 (glue88 (P43leaf) (glue90 (P44leaf) (P45leaf))) (glue93 (glue94 (P46leaf) (P47leaf)) (glue97 (P48leaf) (glue99 (P49leaf) (P50leaf))))) (glue102 (glue103 (glue104 (P51leaf) (P52leaf)) (glue107 (glue108 (P53leaf) (P54leaf)) (P55leaf))) (glue112 (glue113 (P56leaf) (P57leaf)) (glue116 (P58leaf) (P59leaf))))))

#print axioms cell2_root

/-- **The tree in the bank-reduction `hcell` shape** (the same literals). -/
theorem cell2_hcell  : ∀ x : Fin 3 → ℝ,
    x 0 ∈ Set.Icc (((40401 : ℝ) / 10000)) (((184780735029 : ℝ) / 40000000000)) ∧
    x 1 ∈ Set.Icc (((402755033013 : ℝ) / 80000000000)) (((485510066029 : ℝ) / 80000000000)) ∧
    x 2 ∈ Set.Icc ((4 : ℝ)) (((1611020132059 : ℝ) / 320000000000)) →
    0 < f263 x := by
  intro x hx
  refine cell2_root  x ?_
  intro k
  fin_cases k
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2

#print axioms cell2_hcell


end Wt0Sib.C2
end Kepler.Text.TaylorSecond
