/-
wt0 sibling-cell glue (prep-QZECFIC wt0,6) — lane `wt0-cells7-r1-w1`.

Each glue node is one 1-D split of the reconstructed bisection tree: the
parent box is the union of the two children boxes, so the parent's
`f263`-positivity follows from the children's.  No arithmetic.
-/
import Kepler.Text.TaylorSecond.Wt0W.Cell6Passes1
import Kepler.Text.TaylorSecond.Wt0W.Cell6Passes2

namespace Kepler.Text.TaylorSecond
namespace Wt0Sib.C6

open Kepler.Text
open HOL2
open Wt0Jet
open NLI2
open Wt0GI
open Wt0GILeaf
open Wt0Cell

set_option autoImplicit false


/-- glue `5` (axis x4): box of `6` ∪ box of `7`. -/
noncomputable def G5Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((361377516507 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G5Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((185860947817 : ℝ) / 40000000000), ((528551006603 : ℝ) / 128000000000)]
def G5Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G5Lo k) (G5Hi k)}

theorem glue5
    (h1 : ∀ x ∈ P0Box, 0 < f263 x)
    (h2 : ∀ x ∈ P1Box, 0 < f263 x) :
    ∀ x ∈ G5Box, 0 < f263 x := by
  intro x hx
  simp only [G5Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((533363006603 : ℝ) / 128000000000)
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
    have hc' : ((533363006603 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G5Lo, G5Hi, P1LoR, P1HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `4` (axis x6): box of `5` ∪ box of `8`. -/
noncomputable def G4Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((361377516507 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G4Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((185860947817 : ℝ) / 40000000000), ((272551006603 : ℝ) / 64000000000)]
def G4Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G4Lo k) (G4Hi k)}

theorem glue4
    (h1 : ∀ x ∈ G5Box, 0 < f263 x)
    (h2 : ∀ x ∈ P2Box, 0 < f263 x) :
    ∀ x ∈ G4Box, 0 < f263 x := by
  intro x hx
  simp only [G4Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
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
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G4Lo, G4Hi, P2LoR, P2HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `9` (axis x6): box of `10` ∪ box of `11`. -/
noncomputable def G9Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((185860947817 : ℝ) / 40000000000), (4 : ℝ)]
noncomputable def G9Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((3056530198087 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
def G9Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G9Lo k) (G9Hi k)}

theorem glue9
    (h1 : ∀ x ∈ P3Box, 0 < f263 x)
    (h2 : ∀ x ∈ P4Box, 0 < f263 x) :
    ∀ x ∈ G9Box, 0 < f263 x := by
  intro x hx
  simp only [G9Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G9Lo, G9Hi, P3LoR, P3HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G9Lo, G9Hi, P4LoR, P4HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `3` (axis x5): box of `4` ∪ box of `9`. -/
noncomputable def G3Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((361377516507 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G3Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((3056530198087 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
def G3Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G3Lo k) (G3Hi k)}

theorem glue3
    (h1 : ∀ x ∈ G4Box, 0 < f263 x)
    (h2 : ∀ x ∈ G9Box, 0 < f263 x) :
    ∀ x ∈ G3Box, 0 < f263 x := by
  intro x hx
  simp only [G3Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((185860947817 : ℝ) / 40000000000)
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
    have hc' : ((185860947817 : ℝ) / 40000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G3Lo, G3Hi, G9Lo, G9Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `13` (axis x5): box of `14` ∪ box of `15`. -/
noncomputable def G13Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((361377516507 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G13Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((3056530198087 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000)]
def G13Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G13Lo k) (G13Hi k)}

theorem glue13
    (h1 : ∀ x ∈ P5Box, 0 < f263 x)
    (h2 : ∀ x ∈ P6Box, 0 < f263 x) :
    ∀ x ∈ G13Box, 0 < f263 x := by
  intro x hx
  simp only [G13Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((185860947817 : ℝ) / 40000000000)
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
    have hc' : ((185860947817 : ℝ) / 40000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G13Lo, G13Hi, P6LoR, P6HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `16` (axis x6): box of `17` ∪ box of `18`. -/
noncomputable def G16Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((361377516507 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G16Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((3056530198087 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G16Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G16Lo k) (G16Hi k)}

theorem glue16
    (h1 : ∀ x ∈ P7Box, 0 < f263 x)
    (h2 : ∀ x ∈ P8Box, 0 < f263 x) :
    ∀ x ∈ G16Box, 0 < f263 x := by
  intro x hx
  simp only [G16Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G16Lo, G16Hi, P7LoR, P7HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G16Lo, G16Hi, P8LoR, P8HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `12` (axis x6): box of `13` ∪ box of `16`. -/
noncomputable def G12Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((361377516507 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G12Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((3056530198087 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G12Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G12Lo k) (G12Hi k)}

theorem glue12
    (h1 : ∀ x ∈ G13Box, 0 < f263 x)
    (h2 : ∀ x ∈ G16Box, 0 < f263 x) :
    ∀ x ∈ G12Box, 0 < f263 x := by
  intro x hx
  simp only [G12Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G12Lo, G12Hi, G13Lo, G13Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G12Lo, G12Hi, G16Lo, G16Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `2` (axis x6): box of `3` ∪ box of `12`. -/
noncomputable def G2Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((361377516507 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G2Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((3056530198087 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G2Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G2Lo k) (G2Hi k)}

theorem glue2
    (h1 : ∀ x ∈ G3Box, 0 < f263 x)
    (h2 : ∀ x ∈ G12Box, 0 < f263 x) :
    ∀ x ∈ G2Box, 0 < f263 x := by
  intro x hx
  simp only [G2Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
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
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G2Lo, G2Hi, G12Lo, G12Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `21` (axis x5): box of `22` ∪ box of `23`. -/
noncomputable def G21Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((361377516507 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G21Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((3056530198087 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
def G21Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G21Lo k) (G21Hi k)}

theorem glue21
    (h1 : ∀ x ∈ P9Box, 0 < f263 x)
    (h2 : ∀ x ∈ P10Box, 0 < f263 x) :
    ∀ x ∈ G21Box, 0 < f263 x := by
  intro x hx
  simp only [G21Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((185860947817 : ℝ) / 40000000000)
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
    have hc' : ((185860947817 : ℝ) / 40000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G21Lo, G21Hi, P10LoR, P10HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `26` (axis x6): box of `27` ∪ box of `28`. -/
noncomputable def G26Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((361377516507 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G26Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((3056530198087 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G26Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G26Lo k) (G26Hi k)}

theorem glue26
    (h1 : ∀ x ∈ P12Box, 0 < f263 x)
    (h2 : ∀ x ∈ P13Box, 0 < f263 x) :
    ∀ x ∈ G26Box, 0 < f263 x := by
  intro x hx
  simp only [G26Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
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
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G26Lo, G26Hi, P13LoR, P13HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `24` (axis x6): box of `25` ∪ box of `26`. -/
noncomputable def G24Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((361377516507 : ℝ) / 80000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G24Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((3056530198087 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G24Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G24Lo k) (G24Hi k)}

theorem glue24
    (h1 : ∀ x ∈ P11Box, 0 < f263 x)
    (h2 : ∀ x ∈ G26Box, 0 < f263 x) :
    ∀ x ∈ G24Box, 0 < f263 x := by
  intro x hx
  simp only [G24Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G24Lo, G24Hi, P11LoR, P11HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G24Lo, G24Hi, G26Lo, G26Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `20` (axis x6): box of `21` ∪ box of `24`. -/
noncomputable def G20Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((361377516507 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G20Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((3056530198087 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G20Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G20Lo k) (G20Hi k)}

theorem glue20
    (h1 : ∀ x ∈ G21Box, 0 < f263 x)
    (h2 : ∀ x ∈ G24Box, 0 < f263 x) :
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
      simp only [G20Lo, G20Hi, G24Lo, G24Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `31` (axis x6): box of `32` ∪ box of `33`. -/
noncomputable def G31Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((361377516507 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G31Hi : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), ((3056530198087 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000)]
def G31Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G31Lo k) (G31Hi k)}

theorem glue31
    (h1 : ∀ x ∈ P14Box, 0 < f263 x)
    (h2 : ∀ x ∈ P15Box, 0 < f263 x) :
    ∀ x ∈ G31Box, 0 < f263 x := by
  intro x hx
  simp only [G31Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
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
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G31Lo, G31Hi, P15LoR, P15HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `34` (axis x6): box of `35` ∪ box of `36`. -/
noncomputable def G34Lo : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), ((361377516507 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G34Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((3056530198087 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000)]
def G34Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G34Lo k) (G34Hi k)}

theorem glue34
    (h1 : ∀ x ∈ P16Box, 0 < f263 x)
    (h2 : ∀ x ∈ P17Box, 0 < f263 x) :
    ∀ x ∈ G34Box, 0 < f263 x := by
  intro x hx
  simp only [G34Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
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
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G34Lo, G34Hi, P17LoR, P17HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `30` (axis x4): box of `31` ∪ box of `34`. -/
noncomputable def G30Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((361377516507 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G30Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((3056530198087 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000)]
def G30Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G30Lo k) (G30Hi k)}

theorem glue30
    (h1 : ∀ x ∈ G31Box, 0 < f263 x)
    (h2 : ∀ x ∈ G34Box, 0 < f263 x) :
    ∀ x ∈ G30Box, 0 < f263 x := by
  intro x hx
  simp only [G30Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3072570198089 : ℝ) / 640000000000)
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
    have hc' : ((3072570198089 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G30Lo, G30Hi, G34Lo, G34Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `38` (axis x4): box of `39` ∪ box of `40`. -/
noncomputable def G38Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((361377516507 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G38Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((3056530198087 : ℝ) / 640000000000), ((3056530198089 : ℝ) / 640000000000)]
def G38Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G38Lo k) (G38Hi k)}

theorem glue38
    (h1 : ∀ x ∈ P18Box, 0 < f263 x)
    (h2 : ∀ x ∈ P19Box, 0 < f263 x) :
    ∀ x ∈ G38Box, 0 < f263 x := by
  intro x hx
  simp only [G38Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3072570198089 : ℝ) / 640000000000)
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
    have hc' : ((3072570198089 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G38Lo, G38Hi, P19LoR, P19HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `37` (axis x6): box of `38` ∪ box of `41`. -/
noncomputable def G37Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((361377516507 : ℝ) / 80000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G37Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((3056530198087 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G37Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G37Lo k) (G37Hi k)}

theorem glue37
    (h1 : ∀ x ∈ G38Box, 0 < f263 x)
    (h2 : ∀ x ∈ P20Box, 0 < f263 x) :
    ∀ x ∈ G37Box, 0 < f263 x := by
  intro x hx
  simp only [G37Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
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
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G37Lo, G37Hi, P20LoR, P20HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `29` (axis x6): box of `30` ∪ box of `37`. -/
noncomputable def G29Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((361377516507 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G29Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((3056530198087 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G29Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G29Lo k) (G29Hi k)}

theorem glue29
    (h1 : ∀ x ∈ G30Box, 0 < f263 x)
    (h2 : ∀ x ∈ G37Box, 0 < f263 x) :
    ∀ x ∈ G29Box, 0 < f263 x := by
  intro x hx
  simp only [G29Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G29Lo, G29Hi, G37Lo, G37Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `19` (axis x4): box of `20` ∪ box of `29`. -/
noncomputable def G19Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((361377516507 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G19Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((3056530198087 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G19Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G19Lo k) (G19Hi k)}

theorem glue19
    (h1 : ∀ x ∈ G20Box, 0 < f263 x)
    (h2 : ∀ x ∈ G29Box, 0 < f263 x) :
    ∀ x ∈ G19Box, 0 < f263 x := by
  intro x hx
  simp only [G19Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((2910268132059 : ℝ) / 640000000000)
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
    have hc' : ((2910268132059 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G19Lo, G19Hi, G29Lo, G29Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `1` (axis x4): box of `2` ∪ box of `19`. -/
noncomputable def G1Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((361377516507 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G1Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((3056530198087 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000)]
def G1Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G1Lo k) (G1Hi k)}

theorem glue1
    (h1 : ∀ x ∈ G2Box, 0 < f263 x)
    (h2 : ∀ x ∈ G19Box, 0 < f263 x) :
    ∀ x ∈ G1Box, 0 < f263 x := by
  intro x hx
  simp only [G1Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((274796606603 : ℝ) / 64000000000)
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
    have hc' : ((274796606603 : ℝ) / 64000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G1Lo, G1Hi, G19Lo, G19Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `45` (axis x6): box of `46` ∪ box of `47`. -/
noncomputable def G45Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((3056530198087 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G45Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((3139285231103 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
def G45Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G45Lo k) (G45Hi k)}

theorem glue45
    (h1 : ∀ x ∈ P21Box, 0 < f263 x)
    (h2 : ∀ x ∈ P22Box, 0 < f263 x) :
    ∀ x ∈ G45Box, 0 < f263 x := by
  intro x hx
  simp only [G45Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G45Lo, G45Hi, P21LoR, P21HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G45Lo, G45Hi, P22LoR, P22HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `48` (axis x6): box of `49` ∪ box of `50`. -/
noncomputable def G48Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((3139285231103 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G48Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000), ((272551006603 : ℝ) / 64000000000)]
def G48Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G48Lo k) (G48Hi k)}

theorem glue48
    (h1 : ∀ x ∈ P23Box, 0 < f263 x)
    (h2 : ∀ x ∈ P24Box, 0 < f263 x) :
    ∀ x ∈ G48Box, 0 < f263 x := by
  intro x hx
  simp only [G48Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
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
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G48Lo, G48Hi, P24LoR, P24HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `44` (axis x5): box of `45` ∪ box of `48`. -/
noncomputable def G44Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((3056530198087 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G44Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000), ((272551006603 : ℝ) / 64000000000)]
def G44Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G44Lo k) (G44Hi k)}

theorem glue44
    (h1 : ∀ x ∈ G45Box, 0 < f263 x)
    (h2 : ∀ x ∈ G48Box, 0 < f263 x) :
    ∀ x ∈ G44Box, 0 < f263 x := by
  intro x hx
  simp only [G44Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3139285231103 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G44Lo, G44Hi, G45Lo, G45Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3139285231103 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G44Lo, G44Hi, G48Lo, G48Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `52` (axis x5): box of `53` ∪ box of `54`. -/
noncomputable def G52Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((3056530198087 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G52Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000), ((2891020132059 : ℝ) / 640000000000)]
def G52Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G52Lo k) (G52Hi k)}

theorem glue52
    (h1 : ∀ x ∈ P25Box, 0 < f263 x)
    (h2 : ∀ x ∈ P26Box, 0 < f263 x) :
    ∀ x ∈ G52Box, 0 < f263 x := by
  intro x hx
  simp only [G52Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3139285231103 : ℝ) / 640000000000)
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
    have hc' : ((3139285231103 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G52Lo, G52Hi, P26LoR, P26HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `55` (axis x6): box of `56` ∪ box of `57`. -/
noncomputable def G55Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((3056530198087 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G55Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G55Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G55Lo k) (G55Hi k)}

theorem glue55
    (h1 : ∀ x ∈ P27Box, 0 < f263 x)
    (h2 : ∀ x ∈ P28Box, 0 < f263 x) :
    ∀ x ∈ G55Box, 0 < f263 x := by
  intro x hx
  simp only [G55Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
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
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G55Lo, G55Hi, P28LoR, P28HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `51` (axis x6): box of `52` ∪ box of `55`. -/
noncomputable def G51Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((3056530198087 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G51Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G51Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G51Lo k) (G51Hi k)}

theorem glue51
    (h1 : ∀ x ∈ G52Box, 0 < f263 x)
    (h2 : ∀ x ∈ G55Box, 0 < f263 x) :
    ∀ x ∈ G51Box, 0 < f263 x := by
  intro x hx
  simp only [G51Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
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
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G51Lo, G51Hi, G55Lo, G55Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `43` (axis x6): box of `44` ∪ box of `51`. -/
noncomputable def G43Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((3056530198087 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G43Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G43Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G43Lo k) (G43Hi k)}

theorem glue43
    (h1 : ∀ x ∈ G44Box, 0 < f263 x)
    (h2 : ∀ x ∈ G51Box, 0 < f263 x) :
    ∀ x ∈ G43Box, 0 < f263 x := by
  intro x hx
  simp only [G43Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G43Lo, G43Hi, G44Lo, G44Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G43Lo, G43Hi, G51Lo, G51Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `60` (axis x5): box of `61` ∪ box of `62`. -/
noncomputable def G60Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((3056530198087 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G60Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000), ((272551006603 : ℝ) / 64000000000)]
def G60Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G60Lo k) (G60Hi k)}

theorem glue60
    (h1 : ∀ x ∈ P29Box, 0 < f263 x)
    (h2 : ∀ x ∈ P30Box, 0 < f263 x) :
    ∀ x ∈ G60Box, 0 < f263 x := by
  intro x hx
  simp only [G60Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3139285231103 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G60Lo, G60Hi, P29LoR, P29HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3139285231103 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G60Lo, G60Hi, P30LoR, P30HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `65` (axis x6): box of `66` ∪ box of `67`. -/
noncomputable def G65Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((3056530198087 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G65Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G65Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G65Lo k) (G65Hi k)}

theorem glue65
    (h1 : ∀ x ∈ P32Box, 0 < f263 x)
    (h2 : ∀ x ∈ P33Box, 0 < f263 x) :
    ∀ x ∈ G65Box, 0 < f263 x := by
  intro x hx
  simp only [G65Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G65Lo, G65Hi, P32LoR, P32HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G65Lo, G65Hi, P33LoR, P33HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `63` (axis x6): box of `64` ∪ box of `65`. -/
noncomputable def G63Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((3056530198087 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G63Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G63Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G63Lo k) (G63Hi k)}

theorem glue63
    (h1 : ∀ x ∈ P31Box, 0 < f263 x)
    (h2 : ∀ x ∈ G65Box, 0 < f263 x) :
    ∀ x ∈ G63Box, 0 < f263 x := by
  intro x hx
  simp only [G63Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G63Lo, G63Hi, P31LoR, P31HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G63Lo, G63Hi, G65Lo, G65Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `59` (axis x6): box of `60` ∪ box of `63`. -/
noncomputable def G59Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((3056530198087 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G59Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G59Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G59Lo k) (G59Hi k)}

theorem glue59
    (h1 : ∀ x ∈ G60Box, 0 < f263 x)
    (h2 : ∀ x ∈ G63Box, 0 < f263 x) :
    ∀ x ∈ G59Box, 0 < f263 x := by
  intro x hx
  simp only [G59Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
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
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G59Lo, G59Hi, G63Lo, G63Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `69` (axis x4): box of `70` ∪ box of `71`. -/
noncomputable def G69Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((3056530198087 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G69Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000), ((272551006603 : ℝ) / 64000000000)]
def G69Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G69Lo k) (G69Hi k)}

theorem glue69
    (h1 : ∀ x ∈ P34Box, 0 < f263 x)
    (h2 : ∀ x ∈ P35Box, 0 < f263 x) :
    ∀ x ∈ G69Box, 0 < f263 x := by
  intro x hx
  simp only [G69Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3072570198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G69Lo, G69Hi, P34LoR, P34HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3072570198089 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G69Lo, G69Hi, P35LoR, P35HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `73` (axis x4): box of `74` ∪ box of `75`. -/
noncomputable def G73Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((3056530198087 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G73Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000), ((2891020132059 : ℝ) / 640000000000)]
def G73Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G73Lo k) (G73Hi k)}

theorem glue73
    (h1 : ∀ x ∈ P36Box, 0 < f263 x)
    (h2 : ∀ x ∈ P37Box, 0 < f263 x) :
    ∀ x ∈ G73Box, 0 < f263 x := by
  intro x hx
  simp only [G73Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3072570198089 : ℝ) / 640000000000)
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
    have hc' : ((3072570198089 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G73Lo, G73Hi, P37LoR, P37HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `76` (axis x6): box of `77` ∪ box of `78`. -/
noncomputable def G76Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((3056530198087 : ℝ) / 640000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G76Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G76Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G76Lo k) (G76Hi k)}

theorem glue76
    (h1 : ∀ x ∈ P38Box, 0 < f263 x)
    (h2 : ∀ x ∈ P39Box, 0 < f263 x) :
    ∀ x ∈ G76Box, 0 < f263 x := by
  intro x hx
  simp only [G76Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G76Lo, G76Hi, P38LoR, P38HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G76Lo, G76Hi, P39LoR, P39HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `72` (axis x6): box of `73` ∪ box of `76`. -/
noncomputable def G72Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((3056530198087 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G72Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G72Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G72Lo k) (G72Hi k)}

theorem glue72
    (h1 : ∀ x ∈ G73Box, 0 < f263 x)
    (h2 : ∀ x ∈ G76Box, 0 < f263 x) :
    ∀ x ∈ G72Box, 0 < f263 x := by
  intro x hx
  simp only [G72Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G72Lo, G72Hi, G73Lo, G73Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G72Lo, G72Hi, G76Lo, G76Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `68` (axis x6): box of `69` ∪ box of `72`. -/
noncomputable def G68Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((3056530198087 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G68Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G68Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G68Lo k) (G68Hi k)}

theorem glue68
    (h1 : ∀ x ∈ G69Box, 0 < f263 x)
    (h2 : ∀ x ∈ G72Box, 0 < f263 x) :
    ∀ x ∈ G68Box, 0 < f263 x := by
  intro x hx
  simp only [G68Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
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
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G68Lo, G68Hi, G72Lo, G72Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `58` (axis x4): box of `59` ∪ box of `68`. -/
noncomputable def G58Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((3056530198087 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G58Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G58Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G58Lo k) (G58Hi k)}

theorem glue58
    (h1 : ∀ x ∈ G59Box, 0 < f263 x)
    (h2 : ∀ x ∈ G68Box, 0 < f263 x) :
    ∀ x ∈ G58Box, 0 < f263 x := by
  intro x hx
  simp only [G58Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((2910268132059 : ℝ) / 640000000000)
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
    have hc' : ((2910268132059 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G58Lo, G58Hi, G68Lo, G68Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `42` (axis x4): box of `43` ∪ box of `58`. -/
noncomputable def G42Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((3056530198087 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G42Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G42Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G42Lo k) (G42Hi k)}

theorem glue42
    (h1 : ∀ x ∈ G43Box, 0 < f263 x)
    (h2 : ∀ x ∈ G58Box, 0 < f263 x) :
    ∀ x ∈ G42Box, 0 < f263 x := by
  intro x hx
  simp only [G42Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((274796606603 : ℝ) / 64000000000)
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
    have hc' : ((274796606603 : ℝ) / 64000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G42Lo, G42Hi, G58Lo, G58Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `0` (axis x5): box of `1` ∪ box of `42`. -/
noncomputable def G0Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((361377516507 : ℝ) / 80000000000), (4 : ℝ)]
noncomputable def G0Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000), ((1611020132059 : ℝ) / 320000000000)]
def G0Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G0Lo k) (G0Hi k)}

theorem glue0
    (h1 : ∀ x ∈ G1Box, 0 < f263 x)
    (h2 : ∀ x ∈ G42Box, 0 < f263 x) :
    ∀ x ∈ G0Box, 0 < f263 x := by
  intro x hx
  simp only [G0Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((3056530198087 : ℝ) / 640000000000)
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
    have hc' : ((3056530198087 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G0Lo, G0Hi, G42Lo, G42Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- **The whole tree**: `0 < f263` on the cell root box
(40 pass leaves + 39 glue, applied bottom-up). -/
theorem cell6_root  : ∀ x ∈ G0Box, 0 < f263 x :=
  glue0 (glue1 (glue2 (glue3 (glue4 (glue5 (P0leaf) (P1leaf)) (P2leaf)) (glue9 (P3leaf) (P4leaf))) (glue12 (glue13 (P5leaf) (P6leaf)) (glue16 (P7leaf) (P8leaf)))) (glue19 (glue20 (glue21 (P9leaf) (P10leaf)) (glue24 (P11leaf) (glue26 (P12leaf) (P13leaf)))) (glue29 (glue30 (glue31 (P14leaf) (P15leaf)) (glue34 (P16leaf) (P17leaf))) (glue37 (glue38 (P18leaf) (P19leaf)) (P20leaf))))) (glue42 (glue43 (glue44 (glue45 (P21leaf) (P22leaf)) (glue48 (P23leaf) (P24leaf))) (glue51 (glue52 (P25leaf) (P26leaf)) (glue55 (P27leaf) (P28leaf)))) (glue58 (glue59 (glue60 (P29leaf) (P30leaf)) (glue63 (P31leaf) (glue65 (P32leaf) (P33leaf)))) (glue68 (glue69 (P34leaf) (P35leaf)) (glue72 (glue73 (P36leaf) (P37leaf)) (glue76 (P38leaf) (P39leaf))))))

#print axioms cell6_root

/-- **The tree in the bank-reduction `hcell` shape** (the same literals). -/
theorem cell6_hcell  : ∀ x : Fin 3 → ℝ,
    x 0 ∈ Set.Icc (((40401 : ℝ) / 10000)) (((1617436132059 : ℝ) / 320000000000)) ∧
    x 1 ∈ Set.Icc (((361377516507 : ℝ) / 80000000000)) (((1611020132059 : ℝ) / 320000000000)) ∧
    x 2 ∈ Set.Icc ((4 : ℝ)) (((1611020132059 : ℝ) / 320000000000)) →
    0 < f263 x := by
  intro x hx
  refine cell6_root  x ?_
  intro k
  fin_cases k
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2

#print axioms cell6_hcell


end Wt0Sib.C6
end Kepler.Text.TaylorSecond
