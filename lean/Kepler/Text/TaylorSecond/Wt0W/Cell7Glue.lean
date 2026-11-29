/-
wt0 sibling-cell glue (prep-QZECFIC wt0,7) — lane `wt0-cells7-r1-w1`.

Each glue node is one 1-D split of the reconstructed bisection tree: the
parent box is the union of the two children boxes, so the parent's
`f263`-positivity follows from the children's.  No arithmetic.
-/
import Kepler.Text.TaylorSecond.Wt0W.Cell7Passes1
import Kepler.Text.TaylorSecond.Wt0W.Cell7Passes2
import Kepler.Text.TaylorSecond.Wt0W.Cell7Passes3
import Kepler.Text.TaylorSecond.Wt0W.Cell7Passes4
import Kepler.Text.TaylorSecond.Wt0W.Cell7Passes5
import Kepler.Text.TaylorSecond.Wt0W.Cell7Passes6
import Kepler.Text.TaylorSecond.Wt0W.Cell7Passes7
import Kepler.Text.TaylorSecond.Wt0W.Cell7Passes8

namespace Kepler.Text.TaylorSecond
namespace Wt0Sib.C7

open Kepler.Text
open HOL2
open Wt0Jet
open NLI2
open Wt0GI
open Wt0GILeaf
open Wt0Cell

set_option autoImplicit false


/-- glue `8` (axis x4): box of `9` ∪ box of `10`. -/
noncomputable def G8Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), (4 : ℝ)]
noncomputable def G8Hi : Fin 3 → ℝ := ![((2595807879127 : ℝ) / 640000000000), ((2570344379127 : ℝ) / 640000000000), ((2570344379127 : ℝ) / 640000000000)]
def G8Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G8Lo k) (G8Hi k)}

theorem glue8
    (h1 : ∀ x ∈ P0Box, 0 < f263 x)
    (h2 : ∀ x ∈ P1Box, 0 < f263 x) :
    ∀ x ∈ G8Box, 0 < f263 x := by
  intro x hx
  simp only [G8Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((647683984891 : ℝ) / 160000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G8Lo, G8Hi, P0LoR, P0HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((647683984891 : ℝ) / 160000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G8Lo, G8Hi, P1LoR, P1HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `7` (axis x6): box of `8` ∪ box of `11`. -/
noncomputable def G7Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), (4 : ℝ)]
noncomputable def G7Hi : Fin 3 → ℝ := ![((2595807879127 : ℝ) / 640000000000), ((2570344379127 : ℝ) / 640000000000), ((1290344379127 : ℝ) / 320000000000)]
def G7Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G7Lo k) (G7Hi k)}

theorem glue7
    (h1 : ∀ x ∈ G8Box, 0 < f263 x)
    (h2 : ∀ x ∈ P2Box, 0 < f263 x) :
    ∀ x ∈ G7Box, 0 < f263 x := by
  intro x hx
  simp only [G7Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2570344379127 : ℝ) / 640000000000)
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
    have hc' : ((2570344379127 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G7Lo, G7Hi, P2LoR, P2HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `13` (axis x6): box of `14` ∪ box of `15`. -/
noncomputable def G13Lo : Fin 3 → ℝ := ![((2595807879127 : ℝ) / 640000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G13Hi : Fin 3 → ℝ := ![((1302975879127 : ℝ) / 320000000000), ((2570344379127 : ℝ) / 640000000000), ((1290344379127 : ℝ) / 320000000000)]
def G13Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G13Lo k) (G13Hi k)}

theorem glue13
    (h1 : ∀ x ∈ P3Box, 0 < f263 x)
    (h2 : ∀ x ∈ P4Box, 0 < f263 x) :
    ∀ x ∈ G13Box, 0 < f263 x := by
  intro x hx
  simp only [G13Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2570344379127 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G13Lo, G13Hi, P3LoR, P3HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2570344379127 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G13Lo, G13Hi, P4LoR, P4HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `16` (axis x4): box of `17` ∪ box of `18`. -/
noncomputable def G16Lo : Fin 3 → ℝ := ![((1302975879127 : ℝ) / 320000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G16Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((2570344379127 : ℝ) / 640000000000), ((1290344379127 : ℝ) / 320000000000)]
def G16Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G16Lo k) (G16Hi k)}

theorem glue16
    (h1 : ∀ x ∈ P5Box, 0 < f263 x)
    (h2 : ∀ x ∈ P6Box, 0 < f263 x) :
    ∀ x ∈ G16Box, 0 < f263 x := by
  intro x hx
  simp only [G16Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((2616095637381 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G16Lo, G16Hi, P5LoR, P5HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2616095637381 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G16Lo, G16Hi, P6LoR, P6HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `12` (axis x4): box of `13` ∪ box of `16`. -/
noncomputable def G12Lo : Fin 3 → ℝ := ![((2595807879127 : ℝ) / 640000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G12Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((2570344379127 : ℝ) / 640000000000), ((1290344379127 : ℝ) / 320000000000)]
def G12Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G12Lo k) (G12Hi k)}

theorem glue12
    (h1 : ∀ x ∈ G13Box, 0 < f263 x)
    (h2 : ∀ x ∈ G16Box, 0 < f263 x) :
    ∀ x ∈ G12Box, 0 < f263 x := by
  intro x hx
  simp only [G12Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1302975879127 : ℝ) / 320000000000)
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
    have hc' : ((1302975879127 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G12Lo, G12Hi, G16Lo, G16Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `6` (axis x4): box of `7` ∪ box of `12`. -/
noncomputable def G6Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), (4 : ℝ)]
noncomputable def G6Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((2570344379127 : ℝ) / 640000000000), ((1290344379127 : ℝ) / 320000000000)]
def G6Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G6Lo k) (G6Hi k)}

theorem glue6
    (h1 : ∀ x ∈ G7Box, 0 < f263 x)
    (h2 : ∀ x ∈ G12Box, 0 < f263 x) :
    ∀ x ∈ G6Box, 0 < f263 x := by
  intro x hx
  simp only [G6Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((2595807879127 : ℝ) / 640000000000)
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
    have hc' : ((2595807879127 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G6Lo, G6Hi, G12Lo, G12Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `22` (axis x4): box of `23` ∪ box of `24`. -/
noncomputable def G22Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((2570344379127 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G22Hi : Fin 3 → ℝ := ![((1302975879127 : ℝ) / 320000000000), ((1290344379127 : ℝ) / 320000000000), ((2570344379127 : ℝ) / 640000000000)]
def G22Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G22Lo k) (G22Hi k)}

theorem glue22
    (h1 : ∀ x ∈ P7Box, 0 < f263 x)
    (h2 : ∀ x ∈ P8Box, 0 < f263 x) :
    ∀ x ∈ G22Box, 0 < f263 x := by
  intro x hx
  simp only [G22Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((2595807879127 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G22Lo, G22Hi, P7LoR, P7HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2595807879127 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G22Lo, G22Hi, P8LoR, P8HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `21` (axis x6): box of `22` ∪ box of `25`. -/
noncomputable def G21Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((2570344379127 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G21Hi : Fin 3 → ℝ := ![((1302975879127 : ℝ) / 320000000000), ((1290344379127 : ℝ) / 320000000000), ((1290344379127 : ℝ) / 320000000000)]
def G21Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G21Lo k) (G21Hi k)}

theorem glue21
    (h1 : ∀ x ∈ G22Box, 0 < f263 x)
    (h2 : ∀ x ∈ P9Box, 0 < f263 x) :
    ∀ x ∈ G21Box, 0 < f263 x := by
  intro x hx
  simp only [G21Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2570344379127 : ℝ) / 640000000000)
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
    have hc' : ((2570344379127 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G21Lo, G21Hi, P9LoR, P9HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `20` (axis x4): box of `21` ∪ box of `26`. -/
noncomputable def G20Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((2570344379127 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G20Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((1290344379127 : ℝ) / 320000000000), ((1290344379127 : ℝ) / 320000000000)]
def G20Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G20Lo k) (G20Hi k)}

theorem glue20
    (h1 : ∀ x ∈ G21Box, 0 < f263 x)
    (h2 : ∀ x ∈ P10Box, 0 < f263 x) :
    ∀ x ∈ G20Box, 0 < f263 x := by
  intro x hx
  simp only [G20Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1302975879127 : ℝ) / 320000000000)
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
    have hc' : ((1302975879127 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G20Lo, G20Hi, P10LoR, P10HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `29` (axis x4): box of `30` ∪ box of `31`. -/
noncomputable def G29Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((1290344379127 : ℝ) / 320000000000), (4 : ℝ)]
noncomputable def G29Hi : Fin 3 → ℝ := ![((1302975879127 : ℝ) / 320000000000), ((650344379127 : ℝ) / 160000000000), ((2570344379127 : ℝ) / 640000000000)]
def G29Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G29Lo k) (G29Hi k)}

theorem glue29
    (h1 : ∀ x ∈ P11Box, 0 < f263 x)
    (h2 : ∀ x ∈ P12Box, 0 < f263 x) :
    ∀ x ∈ G29Box, 0 < f263 x := by
  intro x hx
  simp only [G29Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((2595807879127 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G29Lo, G29Hi, P11LoR, P11HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2595807879127 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G29Lo, G29Hi, P12LoR, P12HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `28` (axis x6): box of `29` ∪ box of `32`. -/
noncomputable def G28Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((1290344379127 : ℝ) / 320000000000), (4 : ℝ)]
noncomputable def G28Hi : Fin 3 → ℝ := ![((1302975879127 : ℝ) / 320000000000), ((650344379127 : ℝ) / 160000000000), ((1290344379127 : ℝ) / 320000000000)]
def G28Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G28Lo k) (G28Hi k)}

theorem glue28
    (h1 : ∀ x ∈ G29Box, 0 < f263 x)
    (h2 : ∀ x ∈ P13Box, 0 < f263 x) :
    ∀ x ∈ G28Box, 0 < f263 x := by
  intro x hx
  simp only [G28Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2570344379127 : ℝ) / 640000000000)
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
    have hc' : ((2570344379127 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G28Lo, G28Hi, P13LoR, P13HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `27` (axis x4): box of `28` ∪ box of `33`. -/
noncomputable def G27Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((1290344379127 : ℝ) / 320000000000), (4 : ℝ)]
noncomputable def G27Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((650344379127 : ℝ) / 160000000000), ((1290344379127 : ℝ) / 320000000000)]
def G27Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G27Lo k) (G27Hi k)}

theorem glue27
    (h1 : ∀ x ∈ G28Box, 0 < f263 x)
    (h2 : ∀ x ∈ P14Box, 0 < f263 x) :
    ∀ x ∈ G27Box, 0 < f263 x := by
  intro x hx
  simp only [G27Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1302975879127 : ℝ) / 320000000000)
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
    have hc' : ((1302975879127 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G27Lo, G27Hi, P14LoR, P14HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `19` (axis x5): box of `20` ∪ box of `27`. -/
noncomputable def G19Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((2570344379127 : ℝ) / 640000000000), (4 : ℝ)]
noncomputable def G19Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((650344379127 : ℝ) / 160000000000), ((1290344379127 : ℝ) / 320000000000)]
def G19Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G19Lo k) (G19Hi k)}

theorem glue19
    (h1 : ∀ x ∈ G20Box, 0 < f263 x)
    (h2 : ∀ x ∈ G27Box, 0 < f263 x) :
    ∀ x ∈ G19Box, 0 < f263 x := by
  intro x hx
  simp only [G19Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((1290344379127 : ℝ) / 320000000000)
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
    have hc' : ((1290344379127 : ℝ) / 320000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G19Lo, G19Hi, G27Lo, G27Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `5` (axis x5): box of `6` ∪ box of `19`. -/
noncomputable def G5Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), (4 : ℝ)]
noncomputable def G5Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((650344379127 : ℝ) / 160000000000), ((1290344379127 : ℝ) / 320000000000)]
def G5Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G5Lo k) (G5Hi k)}

theorem glue5
    (h1 : ∀ x ∈ G6Box, 0 < f263 x)
    (h2 : ∀ x ∈ G19Box, 0 < f263 x) :
    ∀ x ∈ G5Box, 0 < f263 x := by
  intro x hx
  simp only [G5Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((2570344379127 : ℝ) / 640000000000)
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
    have hc' : ((2570344379127 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G5Lo, G5Hi, G19Lo, G19Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `37` (axis x4): box of `38` ∪ box of `39`. -/
noncomputable def G37Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((1290344379127 : ℝ) / 320000000000)]
noncomputable def G37Hi : Fin 3 → ℝ := ![((1302975879127 : ℝ) / 320000000000), ((2570344379127 : ℝ) / 640000000000), ((650344379127 : ℝ) / 160000000000)]
def G37Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G37Lo k) (G37Hi k)}

theorem glue37
    (h1 : ∀ x ∈ P15Box, 0 < f263 x)
    (h2 : ∀ x ∈ P16Box, 0 < f263 x) :
    ∀ x ∈ G37Box, 0 < f263 x := by
  intro x hx
  simp only [G37Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((2595807879127 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G37Lo, G37Hi, P15LoR, P15HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2595807879127 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G37Lo, G37Hi, P16LoR, P16HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `40` (axis x5): box of `41` ∪ box of `42`. -/
noncomputable def G40Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((2570344379127 : ℝ) / 640000000000), ((1290344379127 : ℝ) / 320000000000)]
noncomputable def G40Hi : Fin 3 → ℝ := ![((1302975879127 : ℝ) / 320000000000), ((650344379127 : ℝ) / 160000000000), ((650344379127 : ℝ) / 160000000000)]
def G40Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G40Lo k) (G40Hi k)}

theorem glue40
    (h1 : ∀ x ∈ P17Box, 0 < f263 x)
    (h2 : ∀ x ∈ P18Box, 0 < f263 x) :
    ∀ x ∈ G40Box, 0 < f263 x := by
  intro x hx
  simp only [G40Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((1290344379127 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G40Lo, G40Hi, P17LoR, P17HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1290344379127 : ℝ) / 320000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G40Lo, G40Hi, P18LoR, P18HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `36` (axis x5): box of `37` ∪ box of `40`. -/
noncomputable def G36Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((1290344379127 : ℝ) / 320000000000)]
noncomputable def G36Hi : Fin 3 → ℝ := ![((1302975879127 : ℝ) / 320000000000), ((650344379127 : ℝ) / 160000000000), ((650344379127 : ℝ) / 160000000000)]
def G36Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G36Lo k) (G36Hi k)}

theorem glue36
    (h1 : ∀ x ∈ G37Box, 0 < f263 x)
    (h2 : ∀ x ∈ G40Box, 0 < f263 x) :
    ∀ x ∈ G36Box, 0 < f263 x := by
  intro x hx
  simp only [G36Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((2570344379127 : ℝ) / 640000000000)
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
    have hc' : ((2570344379127 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G36Lo, G36Hi, G40Lo, G40Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `43` (axis x5): box of `44` ∪ box of `45`. -/
noncomputable def G43Lo : Fin 3 → ℝ := ![((1302975879127 : ℝ) / 320000000000), (4 : ℝ), ((1290344379127 : ℝ) / 320000000000)]
noncomputable def G43Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((650344379127 : ℝ) / 160000000000), ((650344379127 : ℝ) / 160000000000)]
def G43Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G43Lo k) (G43Hi k)}

theorem glue43
    (h1 : ∀ x ∈ P19Box, 0 < f263 x)
    (h2 : ∀ x ∈ P20Box, 0 < f263 x) :
    ∀ x ∈ G43Box, 0 < f263 x := by
  intro x hx
  simp only [G43Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((1290344379127 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G43Lo, G43Hi, P19LoR, P19HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1290344379127 : ℝ) / 320000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G43Lo, G43Hi, P20LoR, P20HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `35` (axis x4): box of `36` ∪ box of `43`. -/
noncomputable def G35Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((1290344379127 : ℝ) / 320000000000)]
noncomputable def G35Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((650344379127 : ℝ) / 160000000000), ((650344379127 : ℝ) / 160000000000)]
def G35Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G35Lo k) (G35Hi k)}

theorem glue35
    (h1 : ∀ x ∈ G36Box, 0 < f263 x)
    (h2 : ∀ x ∈ G43Box, 0 < f263 x) :
    ∀ x ∈ G35Box, 0 < f263 x := by
  intro x hx
  simp only [G35Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1302975879127 : ℝ) / 320000000000)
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
    have hc' : ((1302975879127 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G35Lo, G35Hi, G43Lo, G43Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `48` (axis x4): box of `49` ∪ box of `50`. -/
noncomputable def G48Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((650344379127 : ℝ) / 160000000000)]
noncomputable def G48Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((1290344379127 : ℝ) / 320000000000), ((1311033137381 : ℝ) / 320000000000)]
def G48Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G48Lo k) (G48Hi k)}

theorem glue48
    (h1 : ∀ x ∈ P21Box, 0 < f263 x)
    (h2 : ∀ x ∈ P22Box, 0 < f263 x) :
    ∀ x ∈ G48Box, 0 < f263 x := by
  intro x hx
  simp only [G48Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1302975879127 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G48Lo, G48Hi, P21LoR, P21HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1302975879127 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G48Lo, G48Hi, P22LoR, P22HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `47` (axis x6): box of `48` ∪ box of `51`. -/
noncomputable def G47Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((650344379127 : ℝ) / 160000000000)]
noncomputable def G47Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((1290344379127 : ℝ) / 320000000000), ((528551006603 : ℝ) / 128000000000)]
def G47Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G47Lo k) (G47Hi k)}

theorem glue47
    (h1 : ∀ x ∈ G48Box, 0 < f263 x)
    (h2 : ∀ x ∈ P23Box, 0 < f263 x) :
    ∀ x ∈ G47Box, 0 < f263 x := by
  intro x hx
  simp only [G47Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((1311033137381 : ℝ) / 320000000000)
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
    have hc' : ((1311033137381 : ℝ) / 320000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G47Lo, G47Hi, P23LoR, P23HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `52` (axis x4): box of `53` ∪ box of `54`. -/
noncomputable def G52Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((1290344379127 : ℝ) / 320000000000), ((650344379127 : ℝ) / 160000000000)]
noncomputable def G52Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((650344379127 : ℝ) / 160000000000), ((528551006603 : ℝ) / 128000000000)]
def G52Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G52Lo k) (G52Hi k)}

theorem glue52
    (h1 : ∀ x ∈ P24Box, 0 < f263 x)
    (h2 : ∀ x ∈ P25Box, 0 < f263 x) :
    ∀ x ∈ G52Box, 0 < f263 x := by
  intro x hx
  simp only [G52Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1302975879127 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G52Lo, G52Hi, P24LoR, P24HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1302975879127 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G52Lo, G52Hi, P25LoR, P25HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `46` (axis x5): box of `47` ∪ box of `52`. -/
noncomputable def G46Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((650344379127 : ℝ) / 160000000000)]
noncomputable def G46Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((650344379127 : ℝ) / 160000000000), ((528551006603 : ℝ) / 128000000000)]
def G46Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G46Lo k) (G46Hi k)}

theorem glue46
    (h1 : ∀ x ∈ G47Box, 0 < f263 x)
    (h2 : ∀ x ∈ G52Box, 0 < f263 x) :
    ∀ x ∈ G46Box, 0 < f263 x := by
  intro x hx
  simp only [G46Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((1290344379127 : ℝ) / 320000000000)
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
    have hc' : ((1290344379127 : ℝ) / 320000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G46Lo, G46Hi, G52Lo, G52Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `34` (axis x6): box of `35` ∪ box of `46`. -/
noncomputable def G34Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((1290344379127 : ℝ) / 320000000000)]
noncomputable def G34Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((650344379127 : ℝ) / 160000000000), ((528551006603 : ℝ) / 128000000000)]
def G34Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G34Lo k) (G34Hi k)}

theorem glue34
    (h1 : ∀ x ∈ G35Box, 0 < f263 x)
    (h2 : ∀ x ∈ G46Box, 0 < f263 x) :
    ∀ x ∈ G34Box, 0 < f263 x := by
  intro x hx
  simp only [G34Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((650344379127 : ℝ) / 160000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G34Lo, G34Hi, G35Lo, G35Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((650344379127 : ℝ) / 160000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G34Lo, G34Hi, G46Lo, G46Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `4` (axis x6): box of `5` ∪ box of `34`. -/
noncomputable def G4Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), (4 : ℝ)]
noncomputable def G4Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((650344379127 : ℝ) / 160000000000), ((528551006603 : ℝ) / 128000000000)]
def G4Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G4Lo k) (G4Hi k)}

theorem glue4
    (h1 : ∀ x ∈ G5Box, 0 < f263 x)
    (h2 : ∀ x ∈ G34Box, 0 < f263 x) :
    ∀ x ∈ G4Box, 0 < f263 x := by
  intro x hx
  simp only [G4Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((1290344379127 : ℝ) / 320000000000)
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
    have hc' : ((1290344379127 : ℝ) / 320000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G4Lo, G4Hi, G34Lo, G34Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `59` (axis x4): box of `60` ∪ box of `61`. -/
noncomputable def G59Lo : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G59Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((1290344379127 : ℝ) / 320000000000), ((1290344379127 : ℝ) / 320000000000)]
def G59Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G59Lo k) (G59Hi k)}

theorem glue59
    (h1 : ∀ x ∈ P26Box, 0 < f263 x)
    (h2 : ∀ x ∈ P27Box, 0 < f263 x) :
    ∀ x ∈ G59Box, 0 < f263 x := by
  intro x hx
  simp only [G59Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1323263637381 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G59Lo, G59Hi, P26LoR, P26HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1323263637381 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G59Lo, G59Hi, P27LoR, P27HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `58` (axis x6): box of `59` ∪ box of `62`. -/
noncomputable def G58Lo : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G58Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((1290344379127 : ℝ) / 320000000000), ((650344379127 : ℝ) / 160000000000)]
def G58Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G58Lo k) (G58Hi k)}

theorem glue58
    (h1 : ∀ x ∈ G59Box, 0 < f263 x)
    (h2 : ∀ x ∈ P28Box, 0 < f263 x) :
    ∀ x ∈ G58Box, 0 < f263 x := by
  intro x hx
  simp only [G58Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((1290344379127 : ℝ) / 320000000000)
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
    have hc' : ((1290344379127 : ℝ) / 320000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G58Lo, G58Hi, P28LoR, P28HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `63` (axis x4): box of `64` ∪ box of `65`. -/
noncomputable def G63Lo : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((1290344379127 : ℝ) / 320000000000), (4 : ℝ)]
noncomputable def G63Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((650344379127 : ℝ) / 160000000000), ((650344379127 : ℝ) / 160000000000)]
def G63Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G63Lo k) (G63Hi k)}

theorem glue63
    (h1 : ∀ x ∈ P29Box, 0 < f263 x)
    (h2 : ∀ x ∈ P30Box, 0 < f263 x) :
    ∀ x ∈ G63Box, 0 < f263 x := by
  intro x hx
  simp only [G63Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1323263637381 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G63Lo, G63Hi, P29LoR, P29HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1323263637381 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G63Lo, G63Hi, P30LoR, P30HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `57` (axis x5): box of `58` ∪ box of `63`. -/
noncomputable def G57Lo : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G57Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((650344379127 : ℝ) / 160000000000), ((650344379127 : ℝ) / 160000000000)]
def G57Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G57Lo k) (G57Hi k)}

theorem glue57
    (h1 : ∀ x ∈ G58Box, 0 < f263 x)
    (h2 : ∀ x ∈ G63Box, 0 < f263 x) :
    ∀ x ∈ G57Box, 0 < f263 x := by
  intro x hx
  simp only [G57Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((1290344379127 : ℝ) / 320000000000)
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
    have hc' : ((1290344379127 : ℝ) / 320000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G57Lo, G57Hi, G63Lo, G63Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `66` (axis x4): box of `67` ∪ box of `68`. -/
noncomputable def G66Lo : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), (4 : ℝ), ((650344379127 : ℝ) / 160000000000)]
noncomputable def G66Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((650344379127 : ℝ) / 160000000000), ((528551006603 : ℝ) / 128000000000)]
def G66Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G66Lo k) (G66Hi k)}

theorem glue66
    (h1 : ∀ x ∈ P31Box, 0 < f263 x)
    (h2 : ∀ x ∈ P32Box, 0 < f263 x) :
    ∀ x ∈ G66Box, 0 < f263 x := by
  intro x hx
  simp only [G66Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1323263637381 : ℝ) / 320000000000)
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
    have hc' : ((1323263637381 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G66Lo, G66Hi, P32LoR, P32HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `56` (axis x6): box of `57` ∪ box of `66`. -/
noncomputable def G56Lo : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G56Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((650344379127 : ℝ) / 160000000000), ((528551006603 : ℝ) / 128000000000)]
def G56Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G56Lo k) (G56Hi k)}

theorem glue56
    (h1 : ∀ x ∈ G57Box, 0 < f263 x)
    (h2 : ∀ x ∈ G66Box, 0 < f263 x) :
    ∀ x ∈ G56Box, 0 < f263 x := by
  intro x hx
  simp only [G56Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((650344379127 : ℝ) / 160000000000)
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
    have hc' : ((650344379127 : ℝ) / 160000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G56Lo, G56Hi, G66Lo, G66Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `71` (axis x4): box of `72` ∪ box of `73`. -/
noncomputable def G71Lo : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G71Hi : Fin 3 → ℝ := ![((2707390549523 : ℝ) / 640000000000), ((650344379127 : ℝ) / 160000000000), ((650344379127 : ℝ) / 160000000000)]
def G71Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G71Lo k) (G71Hi k)}

theorem glue71
    (h1 : ∀ x ∈ P33Box, 0 < f263 x)
    (h2 : ∀ x ∈ P34Box, 0 < f263 x) :
    ∀ x ∈ G71Box, 0 < f263 x := by
  intro x hx
  simp only [G71Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((2687102791269 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G71Lo, G71Hi, P33LoR, P33HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2687102791269 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G71Lo, G71Hi, P34LoR, P34HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `70` (axis x6): box of `71` ∪ box of `74`. -/
noncomputable def G70Lo : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G70Hi : Fin 3 → ℝ := ![((2707390549523 : ℝ) / 640000000000), ((650344379127 : ℝ) / 160000000000), ((528551006603 : ℝ) / 128000000000)]
def G70Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G70Lo k) (G70Hi k)}

theorem glue70
    (h1 : ∀ x ∈ G71Box, 0 < f263 x)
    (h2 : ∀ x ∈ P35Box, 0 < f263 x) :
    ∀ x ∈ G70Box, 0 < f263 x := by
  intro x hx
  simp only [G70Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((650344379127 : ℝ) / 160000000000)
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
    have hc' : ((650344379127 : ℝ) / 160000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G70Lo, G70Hi, P35LoR, P35HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `75` (axis x6): box of `76` ∪ box of `77`. -/
noncomputable def G75Lo : Fin 3 → ℝ := ![((2707390549523 : ℝ) / 640000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G75Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((650344379127 : ℝ) / 160000000000), ((528551006603 : ℝ) / 128000000000)]
def G75Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G75Lo k) (G75Hi k)}

theorem glue75
    (h1 : ∀ x ∈ P36Box, 0 < f263 x)
    (h2 : ∀ x ∈ P37Box, 0 < f263 x) :
    ∀ x ∈ G75Box, 0 < f263 x := by
  intro x hx
  simp only [G75Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((650344379127 : ℝ) / 160000000000)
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
    have hc' : ((650344379127 : ℝ) / 160000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G75Lo, G75Hi, P37LoR, P37HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `69` (axis x4): box of `70` ∪ box of `75`. -/
noncomputable def G69Lo : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G69Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((650344379127 : ℝ) / 160000000000), ((528551006603 : ℝ) / 128000000000)]
def G69Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G69Lo k) (G69Hi k)}

theorem glue69
    (h1 : ∀ x ∈ G70Box, 0 < f263 x)
    (h2 : ∀ x ∈ G75Box, 0 < f263 x) :
    ∀ x ∈ G69Box, 0 < f263 x := by
  intro x hx
  simp only [G69Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((2707390549523 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G69Lo, G69Hi, G70Lo, G70Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2707390549523 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G69Lo, G69Hi, G75Lo, G75Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `55` (axis x4): box of `56` ∪ box of `69`. -/
noncomputable def G55Lo : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G55Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((650344379127 : ℝ) / 160000000000), ((528551006603 : ℝ) / 128000000000)]
def G55Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G55Lo k) (G55Hi k)}

theorem glue55
    (h1 : ∀ x ∈ G56Box, 0 < f263 x)
    (h2 : ∀ x ∈ G69Box, 0 < f263 x) :
    ∀ x ∈ G55Box, 0 < f263 x := by
  intro x hx
  simp only [G55Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((533363006603 : ℝ) / 128000000000)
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
    have hc' : ((533363006603 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G55Lo, G55Hi, G69Lo, G69Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `3` (axis x4): box of `4` ∪ box of `55`. -/
noncomputable def G3Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), (4 : ℝ)]
noncomputable def G3Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((650344379127 : ℝ) / 160000000000), ((528551006603 : ℝ) / 128000000000)]
def G3Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G3Lo k) (G3Hi k)}

theorem glue3
    (h1 : ∀ x ∈ G4Box, 0 < f263 x)
    (h2 : ∀ x ∈ G55Box, 0 < f263 x) :
    ∀ x ∈ G3Box, 0 < f263 x := by
  intro x hx
  simp only [G3Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((656559879127 : ℝ) / 160000000000)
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
    have hc' : ((656559879127 : ℝ) / 160000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G3Lo, G3Hi, G55Lo, G55Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `82` (axis x4): box of `83` ∪ box of `84`. -/
noncomputable def G82Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((650344379127 : ℝ) / 160000000000), (4 : ℝ)]
noncomputable def G82Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((1311033137381 : ℝ) / 320000000000), ((1290344379127 : ℝ) / 320000000000)]
def G82Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G82Lo k) (G82Hi k)}

theorem glue82
    (h1 : ∀ x ∈ P38Box, 0 < f263 x)
    (h2 : ∀ x ∈ P39Box, 0 < f263 x) :
    ∀ x ∈ G82Box, 0 < f263 x := by
  intro x hx
  simp only [G82Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1302975879127 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G82Lo, G82Hi, P38LoR, P38HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1302975879127 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G82Lo, G82Hi, P39LoR, P39HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `81` (axis x5): box of `82` ∪ box of `85`. -/
noncomputable def G81Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((650344379127 : ℝ) / 160000000000), (4 : ℝ)]
noncomputable def G81Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((528551006603 : ℝ) / 128000000000), ((1290344379127 : ℝ) / 320000000000)]
def G81Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G81Lo k) (G81Hi k)}

theorem glue81
    (h1 : ∀ x ∈ G82Box, 0 < f263 x)
    (h2 : ∀ x ∈ P40Box, 0 < f263 x) :
    ∀ x ∈ G81Box, 0 < f263 x := by
  intro x hx
  simp only [G81Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((1311033137381 : ℝ) / 320000000000)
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
    have hc' : ((1311033137381 : ℝ) / 320000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G81Lo, G81Hi, P40LoR, P40HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `87` (axis x6): box of `88` ∪ box of `89`. -/
noncomputable def G87Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((650344379127 : ℝ) / 160000000000), ((1290344379127 : ℝ) / 320000000000)]
noncomputable def G87Hi : Fin 3 → ℝ := ![((1302975879127 : ℝ) / 320000000000), ((528551006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
def G87Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G87Lo k) (G87Hi k)}

theorem glue87
    (h1 : ∀ x ∈ P41Box, 0 < f263 x)
    (h2 : ∀ x ∈ P42Box, 0 < f263 x) :
    ∀ x ∈ G87Box, 0 < f263 x := by
  intro x hx
  simp only [G87Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((650344379127 : ℝ) / 160000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G87Lo, G87Hi, P41LoR, P41HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((650344379127 : ℝ) / 160000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G87Lo, G87Hi, P42LoR, P42HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `90` (axis x6): box of `91` ∪ box of `92`. -/
noncomputable def G90Lo : Fin 3 → ℝ := ![((1302975879127 : ℝ) / 320000000000), ((650344379127 : ℝ) / 160000000000), ((1290344379127 : ℝ) / 320000000000)]
noncomputable def G90Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((528551006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
def G90Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G90Lo k) (G90Hi k)}

theorem glue90
    (h1 : ∀ x ∈ P43Box, 0 < f263 x)
    (h2 : ∀ x ∈ P44Box, 0 < f263 x) :
    ∀ x ∈ G90Box, 0 < f263 x := by
  intro x hx
  simp only [G90Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((650344379127 : ℝ) / 160000000000)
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
    have hc' : ((650344379127 : ℝ) / 160000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G90Lo, G90Hi, P44LoR, P44HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `86` (axis x4): box of `87` ∪ box of `90`. -/
noncomputable def G86Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((650344379127 : ℝ) / 160000000000), ((1290344379127 : ℝ) / 320000000000)]
noncomputable def G86Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((528551006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
def G86Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G86Lo k) (G86Hi k)}

theorem glue86
    (h1 : ∀ x ∈ G87Box, 0 < f263 x)
    (h2 : ∀ x ∈ G90Box, 0 < f263 x) :
    ∀ x ∈ G86Box, 0 < f263 x := by
  intro x hx
  simp only [G86Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1302975879127 : ℝ) / 320000000000)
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
    have hc' : ((1302975879127 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G86Lo, G86Hi, G90Lo, G90Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `80` (axis x6): box of `81` ∪ box of `86`. -/
noncomputable def G80Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((650344379127 : ℝ) / 160000000000), (4 : ℝ)]
noncomputable def G80Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((528551006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
def G80Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G80Lo k) (G80Hi k)}

theorem glue80
    (h1 : ∀ x ∈ G81Box, 0 < f263 x)
    (h2 : ∀ x ∈ G86Box, 0 < f263 x) :
    ∀ x ∈ G80Box, 0 < f263 x := by
  intro x hx
  simp only [G80Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((1290344379127 : ℝ) / 320000000000)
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
    have hc' : ((1290344379127 : ℝ) / 320000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G80Lo, G80Hi, G86Lo, G86Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `95` (axis x4): box of `96` ∪ box of `97`. -/
noncomputable def G95Lo : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((650344379127 : ℝ) / 160000000000), (4 : ℝ)]
noncomputable def G95Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000), ((650344379127 : ℝ) / 160000000000)]
def G95Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G95Lo k) (G95Hi k)}

theorem glue95
    (h1 : ∀ x ∈ P45Box, 0 < f263 x)
    (h2 : ∀ x ∈ P46Box, 0 < f263 x) :
    ∀ x ∈ G95Box, 0 < f263 x := by
  intro x hx
  simp only [G95Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1323263637381 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G95Lo, G95Hi, P45LoR, P45HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1323263637381 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G95Lo, G95Hi, P46LoR, P46HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `94` (axis x6): box of `95` ∪ box of `98`. -/
noncomputable def G94Lo : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((650344379127 : ℝ) / 160000000000), (4 : ℝ)]
noncomputable def G94Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
def G94Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G94Lo k) (G94Hi k)}

theorem glue94
    (h1 : ∀ x ∈ G95Box, 0 < f263 x)
    (h2 : ∀ x ∈ P47Box, 0 < f263 x) :
    ∀ x ∈ G94Box, 0 < f263 x := by
  intro x hx
  simp only [G94Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((650344379127 : ℝ) / 160000000000)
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
    have hc' : ((650344379127 : ℝ) / 160000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G94Lo, G94Hi, P47LoR, P47HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `100` (axis x4): box of `101` ∪ box of `102`. -/
noncomputable def G100Lo : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((650344379127 : ℝ) / 160000000000), (4 : ℝ)]
noncomputable def G100Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000), ((650344379127 : ℝ) / 160000000000)]
def G100Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G100Lo k) (G100Hi k)}

theorem glue100
    (h1 : ∀ x ∈ P48Box, 0 < f263 x)
    (h2 : ∀ x ∈ P49Box, 0 < f263 x) :
    ∀ x ∈ G100Box, 0 < f263 x := by
  intro x hx
  simp only [G100Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((2707390549523 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G100Lo, G100Hi, P48LoR, P48HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2707390549523 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G100Lo, G100Hi, P49LoR, P49HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `99` (axis x6): box of `100` ∪ box of `103`. -/
noncomputable def G99Lo : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((650344379127 : ℝ) / 160000000000), (4 : ℝ)]
noncomputable def G99Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
def G99Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G99Lo k) (G99Hi k)}

theorem glue99
    (h1 : ∀ x ∈ G100Box, 0 < f263 x)
    (h2 : ∀ x ∈ P50Box, 0 < f263 x) :
    ∀ x ∈ G99Box, 0 < f263 x := by
  intro x hx
  simp only [G99Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((650344379127 : ℝ) / 160000000000)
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
    have hc' : ((650344379127 : ℝ) / 160000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G99Lo, G99Hi, P50LoR, P50HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `93` (axis x4): box of `94` ∪ box of `99`. -/
noncomputable def G93Lo : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((650344379127 : ℝ) / 160000000000), (4 : ℝ)]
noncomputable def G93Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
def G93Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G93Lo k) (G93Hi k)}

theorem glue93
    (h1 : ∀ x ∈ G94Box, 0 < f263 x)
    (h2 : ∀ x ∈ G99Box, 0 < f263 x) :
    ∀ x ∈ G93Box, 0 < f263 x := by
  intro x hx
  simp only [G93Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((533363006603 : ℝ) / 128000000000)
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
    have hc' : ((533363006603 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G93Lo, G93Hi, G99Lo, G99Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `79` (axis x4): box of `80` ∪ box of `93`. -/
noncomputable def G79Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((650344379127 : ℝ) / 160000000000), (4 : ℝ)]
noncomputable def G79Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
def G79Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G79Lo k) (G79Hi k)}

theorem glue79
    (h1 : ∀ x ∈ G80Box, 0 < f263 x)
    (h2 : ∀ x ∈ G93Box, 0 < f263 x) :
    ∀ x ∈ G79Box, 0 < f263 x := by
  intro x hx
  simp only [G79Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((656559879127 : ℝ) / 160000000000)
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
    have hc' : ((656559879127 : ℝ) / 160000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G79Lo, G79Hi, G93Lo, G93Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `108` (axis x4): box of `109` ∪ box of `110`. -/
noncomputable def G108Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((528551006603 : ℝ) / 128000000000), (4 : ℝ)]
noncomputable def G108Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((2684132549523 : ℝ) / 640000000000), ((650344379127 : ℝ) / 160000000000)]
def G108Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G108Lo k) (G108Hi k)}

theorem glue108
    (h1 : ∀ x ∈ P51Box, 0 < f263 x)
    (h2 : ∀ x ∈ P52Box, 0 < f263 x) :
    ∀ x ∈ G108Box, 0 < f263 x := by
  intro x hx
  simp only [G108Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1302975879127 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G108Lo, G108Hi, P51LoR, P51HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1302975879127 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G108Lo, G108Hi, P52LoR, P52HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `107` (axis x5): box of `108` ∪ box of `111`. -/
noncomputable def G107Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((528551006603 : ℝ) / 128000000000), (4 : ℝ)]
noncomputable def G107Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((272551006603 : ℝ) / 64000000000), ((650344379127 : ℝ) / 160000000000)]
def G107Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G107Lo k) (G107Hi k)}

theorem glue107
    (h1 : ∀ x ∈ G108Box, 0 < f263 x)
    (h2 : ∀ x ∈ P53Box, 0 < f263 x) :
    ∀ x ∈ G107Box, 0 < f263 x := by
  intro x hx
  simp only [G107Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((2684132549523 : ℝ) / 640000000000)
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
    have hc' : ((2684132549523 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G107Lo, G107Hi, P53LoR, P53HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `113` (axis x5): box of `114` ∪ box of `115`. -/
noncomputable def G113Lo : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((528551006603 : ℝ) / 128000000000), (4 : ℝ)]
noncomputable def G113Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000), ((650344379127 : ℝ) / 160000000000)]
def G113Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G113Lo k) (G113Hi k)}

theorem glue113
    (h1 : ∀ x ∈ P54Box, 0 < f263 x)
    (h2 : ∀ x ∈ P55Box, 0 < f263 x) :
    ∀ x ∈ G113Box, 0 < f263 x := by
  intro x hx
  simp only [G113Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((2684132549523 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G113Lo, G113Hi, P54LoR, P54HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2684132549523 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G113Lo, G113Hi, P55LoR, P55HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `116` (axis x4): box of `117` ∪ box of `118`. -/
noncomputable def G116Lo : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000), (4 : ℝ)]
noncomputable def G116Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000), ((650344379127 : ℝ) / 160000000000)]
def G116Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G116Lo k) (G116Hi k)}

theorem glue116
    (h1 : ∀ x ∈ P56Box, 0 < f263 x)
    (h2 : ∀ x ∈ P57Box, 0 < f263 x) :
    ∀ x ∈ G116Box, 0 < f263 x := by
  intro x hx
  simp only [G116Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((2707390549523 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G116Lo, G116Hi, P56LoR, P56HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2707390549523 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G116Lo, G116Hi, P57LoR, P57HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `112` (axis x4): box of `113` ∪ box of `116`. -/
noncomputable def G112Lo : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((528551006603 : ℝ) / 128000000000), (4 : ℝ)]
noncomputable def G112Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000), ((650344379127 : ℝ) / 160000000000)]
def G112Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G112Lo k) (G112Hi k)}

theorem glue112
    (h1 : ∀ x ∈ G113Box, 0 < f263 x)
    (h2 : ∀ x ∈ G116Box, 0 < f263 x) :
    ∀ x ∈ G112Box, 0 < f263 x := by
  intro x hx
  simp only [G112Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((533363006603 : ℝ) / 128000000000)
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
    have hc' : ((533363006603 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G112Lo, G112Hi, G116Lo, G116Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `106` (axis x4): box of `107` ∪ box of `112`. -/
noncomputable def G106Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((528551006603 : ℝ) / 128000000000), (4 : ℝ)]
noncomputable def G106Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000), ((650344379127 : ℝ) / 160000000000)]
def G106Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G106Lo k) (G106Hi k)}

theorem glue106
    (h1 : ∀ x ∈ G107Box, 0 < f263 x)
    (h2 : ∀ x ∈ G112Box, 0 < f263 x) :
    ∀ x ∈ G106Box, 0 < f263 x := by
  intro x hx
  simp only [G106Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((656559879127 : ℝ) / 160000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G106Lo, G106Hi, G107Lo, G107Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((656559879127 : ℝ) / 160000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G106Lo, G106Hi, G112Lo, G112Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `121` (axis x4): box of `122` ∪ box of `123`. -/
noncomputable def G121Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((528551006603 : ℝ) / 128000000000), ((650344379127 : ℝ) / 160000000000)]
noncomputable def G121Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((2684132549523 : ℝ) / 640000000000), ((528551006603 : ℝ) / 128000000000)]
def G121Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G121Lo k) (G121Hi k)}

theorem glue121
    (h1 : ∀ x ∈ P58Box, 0 < f263 x)
    (h2 : ∀ x ∈ P59Box, 0 < f263 x) :
    ∀ x ∈ G121Box, 0 < f263 x := by
  intro x hx
  simp only [G121Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((656559879127 : ℝ) / 160000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G121Lo, G121Hi, P58LoR, P58HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((656559879127 : ℝ) / 160000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G121Lo, G121Hi, P59LoR, P59HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `120` (axis x5): box of `121` ∪ box of `124`. -/
noncomputable def G120Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((528551006603 : ℝ) / 128000000000), ((650344379127 : ℝ) / 160000000000)]
noncomputable def G120Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000)]
def G120Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G120Lo k) (G120Hi k)}

theorem glue120
    (h1 : ∀ x ∈ G121Box, 0 < f263 x)
    (h2 : ∀ x ∈ P60Box, 0 < f263 x) :
    ∀ x ∈ G120Box, 0 < f263 x := by
  intro x hx
  simp only [G120Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((2684132549523 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G120Lo, G120Hi, G121Lo, G121Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2684132549523 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G120Lo, G120Hi, P60LoR, P60HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `119` (axis x4): box of `120` ∪ box of `125`. -/
noncomputable def G119Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((528551006603 : ℝ) / 128000000000), ((650344379127 : ℝ) / 160000000000)]
noncomputable def G119Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000)]
def G119Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G119Lo k) (G119Hi k)}

theorem glue119
    (h1 : ∀ x ∈ G120Box, 0 < f263 x)
    (h2 : ∀ x ∈ P61Box, 0 < f263 x) :
    ∀ x ∈ G119Box, 0 < f263 x := by
  intro x hx
  simp only [G119Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((533363006603 : ℝ) / 128000000000)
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
    have hc' : ((533363006603 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G119Lo, G119Hi, P61LoR, P61HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `105` (axis x6): box of `106` ∪ box of `119`. -/
noncomputable def G105Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((528551006603 : ℝ) / 128000000000), (4 : ℝ)]
noncomputable def G105Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000)]
def G105Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G105Lo k) (G105Hi k)}

theorem glue105
    (h1 : ∀ x ∈ G106Box, 0 < f263 x)
    (h2 : ∀ x ∈ G119Box, 0 < f263 x) :
    ∀ x ∈ G105Box, 0 < f263 x := by
  intro x hx
  simp only [G105Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((650344379127 : ℝ) / 160000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G105Lo, G105Hi, G106Lo, G106Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((650344379127 : ℝ) / 160000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G105Lo, G105Hi, G119Lo, G119Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `129` (axis x4): box of `130` ∪ box of `131`. -/
noncomputable def G129Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), (4 : ℝ)]
noncomputable def G129Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((561653019809 : ℝ) / 128000000000), ((650344379127 : ℝ) / 160000000000)]
def G129Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G129Lo k) (G129Hi k)}

theorem glue129
    (h1 : ∀ x ∈ P62Box, 0 < f263 x)
    (h2 : ∀ x ∈ P63Box, 0 < f263 x) :
    ∀ x ∈ G129Box, 0 < f263 x := by
  intro x hx
  simp only [G129Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((656559879127 : ℝ) / 160000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G129Lo, G129Hi, P62LoR, P62HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((656559879127 : ℝ) / 160000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G129Lo, G129Hi, P63LoR, P63HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `128` (axis x6): box of `129` ∪ box of `132`. -/
noncomputable def G128Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), (4 : ℝ)]
noncomputable def G128Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((561653019809 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
def G128Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G128Lo k) (G128Hi k)}

theorem glue128
    (h1 : ∀ x ∈ G129Box, 0 < f263 x)
    (h2 : ∀ x ∈ P64Box, 0 < f263 x) :
    ∀ x ∈ G128Box, 0 < f263 x := by
  intro x hx
  simp only [G128Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((650344379127 : ℝ) / 160000000000)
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
    have hc' : ((650344379127 : ℝ) / 160000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G128Lo, G128Hi, P64LoR, P64HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `127` (axis x5): box of `128` ∪ box of `133`. -/
noncomputable def G127Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), (4 : ℝ)]
noncomputable def G127Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((144551006603 : ℝ) / 32000000000), ((528551006603 : ℝ) / 128000000000)]
def G127Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G127Lo k) (G127Hi k)}

theorem glue127
    (h1 : ∀ x ∈ G128Box, 0 < f263 x)
    (h2 : ∀ x ∈ P65Box, 0 < f263 x) :
    ∀ x ∈ G127Box, 0 < f263 x := by
  intro x hx
  simp only [G127Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((561653019809 : ℝ) / 128000000000)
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
    have hc' : ((561653019809 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G127Lo, G127Hi, P65LoR, P65HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `134` (axis x5): box of `135` ∪ box of `136`. -/
noncomputable def G134Lo : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000), (4 : ℝ)]
noncomputable def G134Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((144551006603 : ℝ) / 32000000000), ((528551006603 : ℝ) / 128000000000)]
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


/-- glue `126` (axis x4): box of `127` ∪ box of `134`. -/
noncomputable def G126Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), (4 : ℝ)]
noncomputable def G126Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((144551006603 : ℝ) / 32000000000), ((528551006603 : ℝ) / 128000000000)]
def G126Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G126Lo k) (G126Hi k)}

theorem glue126
    (h1 : ∀ x ∈ G127Box, 0 < f263 x)
    (h2 : ∀ x ∈ G134Box, 0 < f263 x) :
    ∀ x ∈ G126Box, 0 < f263 x := by
  intro x hx
  simp only [G126Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((533363006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G126Lo, G126Hi, G127Lo, G127Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((533363006603 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G126Lo, G126Hi, G134Lo, G134Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `104` (axis x5): box of `105` ∪ box of `126`. -/
noncomputable def G104Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((528551006603 : ℝ) / 128000000000), (4 : ℝ)]
noncomputable def G104Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((144551006603 : ℝ) / 32000000000), ((528551006603 : ℝ) / 128000000000)]
def G104Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G104Lo k) (G104Hi k)}

theorem glue104
    (h1 : ∀ x ∈ G105Box, 0 < f263 x)
    (h2 : ∀ x ∈ G126Box, 0 < f263 x) :
    ∀ x ∈ G104Box, 0 < f263 x := by
  intro x hx
  simp only [G104Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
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
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G104Lo, G104Hi, G126Lo, G126Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `78` (axis x5): box of `79` ∪ box of `104`. -/
noncomputable def G78Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((650344379127 : ℝ) / 160000000000), (4 : ℝ)]
noncomputable def G78Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((144551006603 : ℝ) / 32000000000), ((528551006603 : ℝ) / 128000000000)]
def G78Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G78Lo k) (G78Hi k)}

theorem glue78
    (h1 : ∀ x ∈ G79Box, 0 < f263 x)
    (h2 : ∀ x ∈ G104Box, 0 < f263 x) :
    ∀ x ∈ G78Box, 0 < f263 x := by
  intro x hx
  simp only [G78Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((528551006603 : ℝ) / 128000000000)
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
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G78Lo, G78Hi, G104Lo, G104Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `2` (axis x5): box of `3` ∪ box of `78`. -/
noncomputable def G2Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), (4 : ℝ)]
noncomputable def G2Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((144551006603 : ℝ) / 32000000000), ((528551006603 : ℝ) / 128000000000)]
def G2Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G2Lo k) (G2Hi k)}

theorem glue2
    (h1 : ∀ x ∈ G3Box, 0 < f263 x)
    (h2 : ∀ x ∈ G78Box, 0 < f263 x) :
    ∀ x ∈ G2Box, 0 < f263 x := by
  intro x hx
  simp only [G2Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((650344379127 : ℝ) / 160000000000)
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
    have hc' : ((650344379127 : ℝ) / 160000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G2Lo, G2Hi, G78Lo, G78Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `142` (axis x4): box of `143` ∪ box of `144`. -/
noncomputable def G142Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G142Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((650344379127 : ℝ) / 160000000000), ((2684132549523 : ℝ) / 640000000000)]
def G142Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G142Lo k) (G142Hi k)}

theorem glue142
    (h1 : ∀ x ∈ P68Box, 0 < f263 x)
    (h2 : ∀ x ∈ P69Box, 0 < f263 x) :
    ∀ x ∈ G142Box, 0 < f263 x := by
  intro x hx
  simp only [G142Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1302975879127 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G142Lo, G142Hi, P68LoR, P68HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1302975879127 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G142Lo, G142Hi, P69LoR, P69HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `141` (axis x6): box of `142` ∪ box of `145`. -/
noncomputable def G141Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G141Hi : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), ((650344379127 : ℝ) / 160000000000), ((272551006603 : ℝ) / 64000000000)]
def G141Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G141Lo k) (G141Hi k)}

theorem glue141
    (h1 : ∀ x ∈ G142Box, 0 < f263 x)
    (h2 : ∀ x ∈ P70Box, 0 < f263 x) :
    ∀ x ∈ G141Box, 0 < f263 x := by
  intro x hx
  simp only [G141Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2684132549523 : ℝ) / 640000000000)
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
    have hc' : ((2684132549523 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G141Lo, G141Hi, P70LoR, P70HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `147` (axis x6): box of `148` ∪ box of `149`. -/
noncomputable def G147Lo : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), (4 : ℝ), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G147Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((650344379127 : ℝ) / 160000000000), ((272551006603 : ℝ) / 64000000000)]
def G147Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G147Lo k) (G147Hi k)}

theorem glue147
    (h1 : ∀ x ∈ P71Box, 0 < f263 x)
    (h2 : ∀ x ∈ P72Box, 0 < f263 x) :
    ∀ x ∈ G147Box, 0 < f263 x := by
  intro x hx
  simp only [G147Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2684132549523 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G147Lo, G147Hi, P71LoR, P71HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2684132549523 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G147Lo, G147Hi, P72LoR, P72HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `150` (axis x4): box of `151` ∪ box of `152`. -/
noncomputable def G150Lo : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), (4 : ℝ), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G150Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((650344379127 : ℝ) / 160000000000), ((272551006603 : ℝ) / 64000000000)]
def G150Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G150Lo k) (G150Hi k)}

theorem glue150
    (h1 : ∀ x ∈ P73Box, 0 < f263 x)
    (h2 : ∀ x ∈ P74Box, 0 < f263 x) :
    ∀ x ∈ G150Box, 0 < f263 x := by
  intro x hx
  simp only [G150Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((2707390549523 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G150Lo, G150Hi, P73LoR, P73HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2707390549523 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G150Lo, G150Hi, P74LoR, P74HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `146` (axis x4): box of `147` ∪ box of `150`. -/
noncomputable def G146Lo : Fin 3 → ℝ := ![((656559879127 : ℝ) / 160000000000), (4 : ℝ), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G146Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((650344379127 : ℝ) / 160000000000), ((272551006603 : ℝ) / 64000000000)]
def G146Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G146Lo k) (G146Hi k)}

theorem glue146
    (h1 : ∀ x ∈ G147Box, 0 < f263 x)
    (h2 : ∀ x ∈ G150Box, 0 < f263 x) :
    ∀ x ∈ G146Box, 0 < f263 x := by
  intro x hx
  simp only [G146Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((533363006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G146Lo, G146Hi, G147Lo, G147Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((533363006603 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G146Lo, G146Hi, G150Lo, G150Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `140` (axis x4): box of `141` ∪ box of `146`. -/
noncomputable def G140Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G140Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((650344379127 : ℝ) / 160000000000), ((272551006603 : ℝ) / 64000000000)]
def G140Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G140Lo k) (G140Hi k)}

theorem glue140
    (h1 : ∀ x ∈ G141Box, 0 < f263 x)
    (h2 : ∀ x ∈ G146Box, 0 < f263 x) :
    ∀ x ∈ G140Box, 0 < f263 x := by
  intro x hx
  simp only [G140Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((656559879127 : ℝ) / 160000000000)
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
    have hc' : ((656559879127 : ℝ) / 160000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G140Lo, G140Hi, G146Lo, G146Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `155` (axis x4): box of `156` ∪ box of `157`. -/
noncomputable def G155Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((650344379127 : ℝ) / 160000000000), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G155Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000), ((2684132549523 : ℝ) / 640000000000)]
def G155Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G155Lo k) (G155Hi k)}

theorem glue155
    (h1 : ∀ x ∈ P75Box, 0 < f263 x)
    (h2 : ∀ x ∈ P76Box, 0 < f263 x) :
    ∀ x ∈ G155Box, 0 < f263 x := by
  intro x hx
  simp only [G155Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((656559879127 : ℝ) / 160000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G155Lo, G155Hi, P75LoR, P75HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((656559879127 : ℝ) / 160000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G155Lo, G155Hi, P76LoR, P76HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `154` (axis x6): box of `155` ∪ box of `158`. -/
noncomputable def G154Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((650344379127 : ℝ) / 160000000000), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G154Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000)]
def G154Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G154Lo k) (G154Hi k)}

theorem glue154
    (h1 : ∀ x ∈ G155Box, 0 < f263 x)
    (h2 : ∀ x ∈ P77Box, 0 < f263 x) :
    ∀ x ∈ G154Box, 0 < f263 x := by
  intro x hx
  simp only [G154Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2684132549523 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G154Lo, G154Hi, G155Lo, G155Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2684132549523 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G154Lo, G154Hi, P77LoR, P77HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `153` (axis x4): box of `154` ∪ box of `159`. -/
noncomputable def G153Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((650344379127 : ℝ) / 160000000000), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G153Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000)]
def G153Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G153Lo k) (G153Hi k)}

theorem glue153
    (h1 : ∀ x ∈ G154Box, 0 < f263 x)
    (h2 : ∀ x ∈ P78Box, 0 < f263 x) :
    ∀ x ∈ G153Box, 0 < f263 x := by
  intro x hx
  simp only [G153Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((533363006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G153Lo, G153Hi, G154Lo, G154Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((533363006603 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G153Lo, G153Hi, P78LoR, P78HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `139` (axis x5): box of `140` ∪ box of `153`. -/
noncomputable def G139Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G139Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000)]
def G139Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G139Lo k) (G139Hi k)}

theorem glue139
    (h1 : ∀ x ∈ G140Box, 0 < f263 x)
    (h2 : ∀ x ∈ G153Box, 0 < f263 x) :
    ∀ x ∈ G139Box, 0 < f263 x := by
  intro x hx
  simp only [G139Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((650344379127 : ℝ) / 160000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G139Lo, G139Hi, G140Lo, G140Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((650344379127 : ℝ) / 160000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G139Lo, G139Hi, G153Lo, G153Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `164` (axis x4): box of `165` ∪ box of `166`. -/
noncomputable def G164Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G164Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((650344379127 : ℝ) / 160000000000), ((561653019809 : ℝ) / 128000000000)]
def G164Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G164Lo k) (G164Hi k)}

theorem glue164
    (h1 : ∀ x ∈ P79Box, 0 < f263 x)
    (h2 : ∀ x ∈ P80Box, 0 < f263 x) :
    ∀ x ∈ G164Box, 0 < f263 x := by
  intro x hx
  simp only [G164Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((656559879127 : ℝ) / 160000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G164Lo, G164Hi, P79LoR, P79HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((656559879127 : ℝ) / 160000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G164Lo, G164Hi, P80LoR, P80HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `163` (axis x5): box of `164` ∪ box of `167`. -/
noncomputable def G163Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G163Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000), ((561653019809 : ℝ) / 128000000000)]
def G163Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G163Lo k) (G163Hi k)}

theorem glue163
    (h1 : ∀ x ∈ G164Box, 0 < f263 x)
    (h2 : ∀ x ∈ P81Box, 0 < f263 x) :
    ∀ x ∈ G163Box, 0 < f263 x := by
  intro x hx
  simp only [G163Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((650344379127 : ℝ) / 160000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G163Lo, G163Hi, G164Lo, G164Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((650344379127 : ℝ) / 160000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G163Lo, G163Hi, P81LoR, P81HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `162` (axis x6): box of `163` ∪ box of `168`. -/
noncomputable def G162Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G162Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000)]
def G162Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G162Lo k) (G162Hi k)}

theorem glue162
    (h1 : ∀ x ∈ G163Box, 0 < f263 x)
    (h2 : ∀ x ∈ P82Box, 0 < f263 x) :
    ∀ x ∈ G162Box, 0 < f263 x := by
  intro x hx
  simp only [G162Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((561653019809 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G162Lo, G162Hi, G163Lo, G163Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((561653019809 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G162Lo, G162Hi, P82LoR, P82HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `169` (axis x6): box of `170` ∪ box of `171`. -/
noncomputable def G169Lo : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G169Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000)]
def G169Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G169Lo k) (G169Hi k)}

theorem glue169
    (h1 : ∀ x ∈ P83Box, 0 < f263 x)
    (h2 : ∀ x ∈ P84Box, 0 < f263 x) :
    ∀ x ∈ G169Box, 0 < f263 x := by
  intro x hx
  simp only [G169Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((561653019809 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G169Lo, G169Hi, P83LoR, P83HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((561653019809 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G169Lo, G169Hi, P84LoR, P84HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `161` (axis x4): box of `162` ∪ box of `169`. -/
noncomputable def G161Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G161Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000)]
def G161Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G161Lo k) (G161Hi k)}

theorem glue161
    (h1 : ∀ x ∈ G162Box, 0 < f263 x)
    (h2 : ∀ x ∈ G169Box, 0 < f263 x) :
    ∀ x ∈ G161Box, 0 < f263 x := by
  intro x hx
  simp only [G161Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((533363006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G161Lo, G161Hi, G162Lo, G162Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((533363006603 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G161Lo, G161Hi, G169Lo, G169Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `173` (axis x4): box of `174` ∪ box of `175`. -/
noncomputable def G173Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G173Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000), ((1486887582537 : ℝ) / 320000000000)]
def G173Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G173Lo k) (G173Hi k)}

theorem glue173
    (h1 : ∀ x ∈ P85Box, 0 < f263 x)
    (h2 : ∀ x ∈ P86Box, 0 < f263 x) :
    ∀ x ∈ G173Box, 0 < f263 x := by
  intro x hx
  simp only [G173Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((533363006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G173Lo, G173Hi, P85LoR, P85HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((533363006603 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G173Lo, G173Hi, P86LoR, P86HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `178` (axis x6): box of `179` ∪ box of `180`. -/
noncomputable def G178Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((3056530198089 : ℝ) / 640000000000)]
noncomputable def G178Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000), ((1611020132059 : ℝ) / 320000000000)]
def G178Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G178Lo k) (G178Hi k)}

theorem glue178
    (h1 : ∀ x ∈ P88Box, 0 < f263 x)
    (h2 : ∀ x ∈ P89Box, 0 < f263 x) :
    ∀ x ∈ G178Box, 0 < f263 x := by
  intro x hx
  simp only [G178Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((6131416467 : ℝ) / 1250000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G178Lo, G178Hi, P88LoR, P88HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((6131416467 : ℝ) / 1250000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G178Lo, G178Hi, P89LoR, P89HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `176` (axis x6): box of `177` ∪ box of `178`. -/
noncomputable def G176Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((1486887582537 : ℝ) / 320000000000)]
noncomputable def G176Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000), ((1611020132059 : ℝ) / 320000000000)]
def G176Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G176Lo k) (G176Hi k)}

theorem glue176
    (h1 : ∀ x ∈ P87Box, 0 < f263 x)
    (h2 : ∀ x ∈ G178Box, 0 < f263 x) :
    ∀ x ∈ G176Box, 0 < f263 x := by
  intro x hx
  simp only [G176Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G176Lo, G176Hi, P87LoR, P87HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G176Lo, G176Hi, G178Lo, G178Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `172` (axis x6): box of `173` ∪ box of `176`. -/
noncomputable def G172Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G172Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000), ((1611020132059 : ℝ) / 320000000000)]
def G172Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G172Lo k) (G172Hi k)}

theorem glue172
    (h1 : ∀ x ∈ G173Box, 0 < f263 x)
    (h2 : ∀ x ∈ G176Box, 0 < f263 x) :
    ∀ x ∈ G172Box, 0 < f263 x := by
  intro x hx
  simp only [G172Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((1486887582537 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G172Lo, G172Hi, G173Lo, G173Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1486887582537 : ℝ) / 320000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G172Lo, G172Hi, G176Lo, G176Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `160` (axis x6): box of `161` ∪ box of `172`. -/
noncomputable def G160Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G160Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000), ((1611020132059 : ℝ) / 320000000000)]
def G160Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G160Lo k) (G160Hi k)}

theorem glue160
    (h1 : ∀ x ∈ G161Box, 0 < f263 x)
    (h2 : ∀ x ∈ G172Box, 0 < f263 x) :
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
      simp only [G160Lo, G160Hi, G172Lo, G172Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `138` (axis x6): box of `139` ∪ box of `160`. -/
noncomputable def G138Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G138Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000), ((1611020132059 : ℝ) / 320000000000)]
def G138Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G138Lo k) (G138Hi k)}

theorem glue138
    (h1 : ∀ x ∈ G139Box, 0 < f263 x)
    (h2 : ∀ x ∈ G160Box, 0 < f263 x) :
    ∀ x ∈ G138Box, 0 < f263 x := by
  intro x hx
  simp only [G138Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G138Lo, G138Hi, G139Lo, G139Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G138Lo, G138Hi, G160Lo, G160Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `185` (axis x4): box of `186` ∪ box of `187`. -/
noncomputable def G185Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((528551006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G185Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((2684132549523 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000)]
def G185Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G185Lo k) (G185Hi k)}

theorem glue185
    (h1 : ∀ x ∈ P90Box, 0 < f263 x)
    (h2 : ∀ x ∈ P91Box, 0 < f263 x) :
    ∀ x ∈ G185Box, 0 < f263 x := by
  intro x hx
  simp only [G185Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((656559879127 : ℝ) / 160000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G185Lo, G185Hi, P90LoR, P90HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((656559879127 : ℝ) / 160000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G185Lo, G185Hi, P91LoR, P91HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `184` (axis x5): box of `185` ∪ box of `188`. -/
noncomputable def G184Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((528551006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G184Hi : Fin 3 → ℝ := ![((533363006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
def G184Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G184Lo k) (G184Hi k)}

theorem glue184
    (h1 : ∀ x ∈ G185Box, 0 < f263 x)
    (h2 : ∀ x ∈ P92Box, 0 < f263 x) :
    ∀ x ∈ G184Box, 0 < f263 x := by
  intro x hx
  simp only [G184Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((2684132549523 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G184Lo, G184Hi, G185Lo, G185Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2684132549523 : ℝ) / 640000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G184Lo, G184Hi, P92LoR, P92HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `183` (axis x4): box of `184` ∪ box of `189`. -/
noncomputable def G183Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((528551006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G183Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
def G183Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G183Lo k) (G183Hi k)}

theorem glue183
    (h1 : ∀ x ∈ G184Box, 0 < f263 x)
    (h2 : ∀ x ∈ P93Box, 0 < f263 x) :
    ∀ x ∈ G183Box, 0 < f263 x := by
  intro x hx
  simp only [G183Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((533363006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G183Lo, G183Hi, G184Lo, G184Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((533363006603 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G183Lo, G183Hi, P93LoR, P93HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `192` (axis x4): box of `193` ∪ box of `194`. -/
noncomputable def G192Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((528551006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G192Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000), ((561653019809 : ℝ) / 128000000000)]
def G192Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G192Lo k) (G192Hi k)}

theorem glue192
    (h1 : ∀ x ∈ P94Box, 0 < f263 x)
    (h2 : ∀ x ∈ P95Box, 0 < f263 x) :
    ∀ x ∈ G192Box, 0 < f263 x := by
  intro x hx
  simp only [G192Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((533363006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G192Lo, G192Hi, P94LoR, P94HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((533363006603 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G192Lo, G192Hi, P95LoR, P95HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `191` (axis x6): box of `192` ∪ box of `195`. -/
noncomputable def G191Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((528551006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G191Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000), ((2891020132059 : ℝ) / 640000000000)]
def G191Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G191Lo k) (G191Hi k)}

theorem glue191
    (h1 : ∀ x ∈ G192Box, 0 < f263 x)
    (h2 : ∀ x ∈ P96Box, 0 < f263 x) :
    ∀ x ∈ G191Box, 0 < f263 x := by
  intro x hx
  simp only [G191Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((561653019809 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G191Lo, G191Hi, G192Lo, G192Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((561653019809 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G191Lo, G191Hi, P96LoR, P96HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `197` (axis x4): box of `198` ∪ box of `199`. -/
noncomputable def G197Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((528551006603 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G197Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000), ((3056530198089 : ℝ) / 640000000000)]
def G197Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G197Lo k) (G197Hi k)}

theorem glue197
    (h1 : ∀ x ∈ P97Box, 0 < f263 x)
    (h2 : ∀ x ∈ P98Box, 0 < f263 x) :
    ∀ x ∈ G197Box, 0 < f263 x := by
  intro x hx
  simp only [G197Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((533363006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G197Lo, G197Hi, P97LoR, P97HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((533363006603 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G197Lo, G197Hi, P98LoR, P98HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `196` (axis x6): box of `197` ∪ box of `200`. -/
noncomputable def G196Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((528551006603 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G196Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000)]
def G196Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G196Lo k) (G196Hi k)}

theorem glue196
    (h1 : ∀ x ∈ G197Box, 0 < f263 x)
    (h2 : ∀ x ∈ P99Box, 0 < f263 x) :
    ∀ x ∈ G196Box, 0 < f263 x := by
  intro x hx
  simp only [G196Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G196Lo, G196Hi, G197Lo, G197Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G196Lo, G196Hi, P99LoR, P99HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `190` (axis x6): box of `191` ∪ box of `196`. -/
noncomputable def G190Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((528551006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G190Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000)]
def G190Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G190Lo k) (G190Hi k)}

theorem glue190
    (h1 : ∀ x ∈ G191Box, 0 < f263 x)
    (h2 : ∀ x ∈ G196Box, 0 < f263 x) :
    ∀ x ∈ G190Box, 0 < f263 x := by
  intro x hx
  simp only [G190Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G190Lo, G190Hi, G191Lo, G191Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G190Lo, G190Hi, G196Lo, G196Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `182` (axis x6): box of `183` ∪ box of `190`. -/
noncomputable def G182Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((528551006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G182Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000)]
def G182Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G182Lo k) (G182Hi k)}

theorem glue182
    (h1 : ∀ x ∈ G183Box, 0 < f263 x)
    (h2 : ∀ x ∈ G190Box, 0 < f263 x) :
    ∀ x ∈ G182Box, 0 < f263 x := by
  intro x hx
  simp only [G182Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G182Lo, G182Hi, G183Lo, G183Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G182Lo, G182Hi, G190Lo, G190Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `203` (axis x4): box of `204` ∪ box of `205`. -/
noncomputable def G203Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G203Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((561653019809 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000)]
def G203Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G203Lo k) (G203Hi k)}

theorem glue203
    (h1 : ∀ x ∈ P100Box, 0 < f263 x)
    (h2 : ∀ x ∈ P101Box, 0 < f263 x) :
    ∀ x ∈ G203Box, 0 < f263 x := by
  intro x hx
  simp only [G203Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((533363006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G203Lo, G203Hi, P100LoR, P100HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((533363006603 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G203Lo, G203Hi, P101LoR, P101HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `207` (axis x4): box of `208` ∪ box of `209`. -/
noncomputable def G207Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G207Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((561653019809 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000)]
def G207Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G207Lo k) (G207Hi k)}

theorem glue207
    (h1 : ∀ x ∈ P102Box, 0 < f263 x)
    (h2 : ∀ x ∈ P103Box, 0 < f263 x) :
    ∀ x ∈ G207Box, 0 < f263 x := by
  intro x hx
  simp only [G207Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((533363006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G207Lo, G207Hi, P102LoR, P102HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((533363006603 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G207Lo, G207Hi, P103LoR, P103HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `210` (axis x6): box of `211` ∪ box of `212`. -/
noncomputable def G210Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G210Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((561653019809 : ℝ) / 128000000000), ((1611020132059 : ℝ) / 320000000000)]
def G210Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G210Lo k) (G210Hi k)}

theorem glue210
    (h1 : ∀ x ∈ P104Box, 0 < f263 x)
    (h2 : ∀ x ∈ P105Box, 0 < f263 x) :
    ∀ x ∈ G210Box, 0 < f263 x := by
  intro x hx
  simp only [G210Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G210Lo, G210Hi, P104LoR, P104HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G210Lo, G210Hi, P105LoR, P105HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `206` (axis x6): box of `207` ∪ box of `210`. -/
noncomputable def G206Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G206Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((561653019809 : ℝ) / 128000000000), ((1611020132059 : ℝ) / 320000000000)]
def G206Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G206Lo k) (G206Hi k)}

theorem glue206
    (h1 : ∀ x ∈ G207Box, 0 < f263 x)
    (h2 : ∀ x ∈ G210Box, 0 < f263 x) :
    ∀ x ∈ G206Box, 0 < f263 x := by
  intro x hx
  simp only [G206Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G206Lo, G206Hi, G207Lo, G207Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G206Lo, G206Hi, G210Lo, G210Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `202` (axis x6): box of `203` ∪ box of `206`. -/
noncomputable def G202Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G202Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((561653019809 : ℝ) / 128000000000), ((1611020132059 : ℝ) / 320000000000)]
def G202Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G202Lo k) (G202Hi k)}

theorem glue202
    (h1 : ∀ x ∈ G203Box, 0 < f263 x)
    (h2 : ∀ x ∈ G206Box, 0 < f263 x) :
    ∀ x ∈ G202Box, 0 < f263 x := by
  intro x hx
  simp only [G202Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G202Lo, G202Hi, G203Lo, G203Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G202Lo, G202Hi, G206Lo, G206Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `214` (axis x6): box of `215` ∪ box of `216`. -/
noncomputable def G214Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((561653019809 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G214Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((144551006603 : ℝ) / 32000000000), ((2891020132059 : ℝ) / 640000000000)]
def G214Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G214Lo k) (G214Hi k)}

theorem glue214
    (h1 : ∀ x ∈ P106Box, 0 < f263 x)
    (h2 : ∀ x ∈ P107Box, 0 < f263 x) :
    ∀ x ∈ G214Box, 0 < f263 x := by
  intro x hx
  simp only [G214Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G214Lo, G214Hi, P106LoR, P106HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G214Lo, G214Hi, P107LoR, P107HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `217` (axis x6): box of `218` ∪ box of `219`. -/
noncomputable def G217Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((561653019809 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G217Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((144551006603 : ℝ) / 32000000000), ((1611020132059 : ℝ) / 320000000000)]
def G217Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G217Lo k) (G217Hi k)}

theorem glue217
    (h1 : ∀ x ∈ P108Box, 0 < f263 x)
    (h2 : ∀ x ∈ P109Box, 0 < f263 x) :
    ∀ x ∈ G217Box, 0 < f263 x := by
  intro x hx
  simp only [G217Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G217Lo, G217Hi, P108LoR, P108HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G217Lo, G217Hi, P109LoR, P109HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `213` (axis x6): box of `214` ∪ box of `217`. -/
noncomputable def G213Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((561653019809 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G213Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((144551006603 : ℝ) / 32000000000), ((1611020132059 : ℝ) / 320000000000)]
def G213Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G213Lo k) (G213Hi k)}

theorem glue213
    (h1 : ∀ x ∈ G214Box, 0 < f263 x)
    (h2 : ∀ x ∈ G217Box, 0 < f263 x) :
    ∀ x ∈ G213Box, 0 < f263 x := by
  intro x hx
  simp only [G213Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G213Lo, G213Hi, G214Lo, G214Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G213Lo, G213Hi, G217Lo, G217Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `201` (axis x5): box of `202` ∪ box of `213`. -/
noncomputable def G201Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((272551006603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G201Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((144551006603 : ℝ) / 32000000000), ((1611020132059 : ℝ) / 320000000000)]
def G201Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G201Lo k) (G201Hi k)}

theorem glue201
    (h1 : ∀ x ∈ G202Box, 0 < f263 x)
    (h2 : ∀ x ∈ G213Box, 0 < f263 x) :
    ∀ x ∈ G201Box, 0 < f263 x := by
  intro x hx
  simp only [G201Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((561653019809 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G201Lo, G201Hi, G202Lo, G202Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((561653019809 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G201Lo, G201Hi, G213Lo, G213Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `181` (axis x5): box of `182` ∪ box of `201`. -/
noncomputable def G181Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), ((528551006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G181Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((144551006603 : ℝ) / 32000000000), ((1611020132059 : ℝ) / 320000000000)]
def G181Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G181Lo k) (G181Hi k)}

theorem glue181
    (h1 : ∀ x ∈ G182Box, 0 < f263 x)
    (h2 : ∀ x ∈ G201Box, 0 < f263 x) :
    ∀ x ∈ G181Box, 0 < f263 x := by
  intro x hx
  simp only [G181Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G181Lo, G181Hi, G182Lo, G182Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G181Lo, G181Hi, G201Lo, G201Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `137` (axis x5): box of `138` ∪ box of `181`. -/
noncomputable def G137Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), ((528551006603 : ℝ) / 128000000000)]
noncomputable def G137Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((144551006603 : ℝ) / 32000000000), ((1611020132059 : ℝ) / 320000000000)]
def G137Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G137Lo k) (G137Hi k)}

theorem glue137
    (h1 : ∀ x ∈ G138Box, 0 < f263 x)
    (h2 : ∀ x ∈ G181Box, 0 < f263 x) :
    ∀ x ∈ G137Box, 0 < f263 x := by
  intro x hx
  simp only [G137Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((528551006603 : ℝ) / 128000000000)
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
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G137Lo, G137Hi, G181Lo, G181Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `1` (axis x6): box of `2` ∪ box of `137`. -/
noncomputable def G1Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), (4 : ℝ)]
noncomputable def G1Hi : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((144551006603 : ℝ) / 32000000000), ((1611020132059 : ℝ) / 320000000000)]
def G1Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G1Lo k) (G1Hi k)}

theorem glue1
    (h1 : ∀ x ∈ G2Box, 0 < f263 x)
    (h2 : ∀ x ∈ G137Box, 0 < f263 x) :
    ∀ x ∈ G1Box, 0 < f263 x := by
  intro x hx
  simp only [G1Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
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
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G1Lo, G1Hi, G137Lo, G137Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `226` (axis x4): box of `227` ∪ box of `228`. -/
noncomputable def G226Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G226Hi : Fin 3 → ℝ := ![((565823419809 : ℝ) / 128000000000), ((650344379127 : ℝ) / 160000000000), ((528551006603 : ℝ) / 128000000000)]
def G226Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G226Lo k) (G226Hi k)}

theorem glue226
    (h1 : ∀ x ∈ P110Box, 0 < f263 x)
    (h2 : ∀ x ∈ P111Box, 0 < f263 x) :
    ∀ x ∈ G226Box, 0 < f263 x := by
  intro x hx
  simp only [G226Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1394270791269 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G226Lo, G226Hi, P110LoR, P110HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1394270791269 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G226Lo, G226Hi, P111LoR, P111HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `225` (axis x5): box of `226` ∪ box of `229`. -/
noncomputable def G225Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G225Hi : Fin 3 → ℝ := ![((565823419809 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
def G225Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G225Lo k) (G225Hi k)}

theorem glue225
    (h1 : ∀ x ∈ G226Box, 0 < f263 x)
    (h2 : ∀ x ∈ P112Box, 0 < f263 x) :
    ∀ x ∈ G225Box, 0 < f263 x := by
  intro x hx
  simp only [G225Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((650344379127 : ℝ) / 160000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G225Lo, G225Hi, G226Lo, G226Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((650344379127 : ℝ) / 160000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G225Lo, G225Hi, P112LoR, P112HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `224` (axis x6): box of `225` ∪ box of `230`. -/
noncomputable def G224Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G224Hi : Fin 3 → ℝ := ![((565823419809 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000)]
def G224Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G224Lo k) (G224Hi k)}

theorem glue224
    (h1 : ∀ x ∈ G225Box, 0 < f263 x)
    (h2 : ∀ x ∈ P113Box, 0 < f263 x) :
    ∀ x ∈ G224Box, 0 < f263 x := by
  intro x hx
  simp only [G224Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G224Lo, G224Hi, G225Lo, G225Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G224Lo, G224Hi, P113LoR, P113HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `232` (axis x4): box of `233` ∪ box of `234`. -/
noncomputable def G232Lo : Fin 3 → ℝ := ![((565823419809 : ℝ) / 128000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G232Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((528551006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
def G232Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G232Lo k) (G232Hi k)}

theorem glue232
    (h1 : ∀ x ∈ P114Box, 0 < f263 x)
    (h2 : ∀ x ∈ P115Box, 0 < f263 x) :
    ∀ x ∈ G232Box, 0 < f263 x := by
  intro x hx
  simp only [G232Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((22419473559 : ℝ) / 5000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G232Lo, G232Hi, P114LoR, P114HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((22419473559 : ℝ) / 5000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G232Lo, G232Hi, P115LoR, P115HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `231` (axis x6): box of `232` ∪ box of `235`. -/
noncomputable def G231Lo : Fin 3 → ℝ := ![((565823419809 : ℝ) / 128000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G231Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((528551006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000)]
def G231Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G231Lo k) (G231Hi k)}

theorem glue231
    (h1 : ∀ x ∈ G232Box, 0 < f263 x)
    (h2 : ∀ x ∈ P116Box, 0 < f263 x) :
    ∀ x ∈ G231Box, 0 < f263 x := by
  intro x hx
  simp only [G231Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G231Lo, G231Hi, G232Lo, G232Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G231Lo, G231Hi, P116LoR, P116HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `223` (axis x4): box of `224` ∪ box of `231`. -/
noncomputable def G223Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G223Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((528551006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000)]
def G223Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G223Lo k) (G223Hi k)}

theorem glue223
    (h1 : ∀ x ∈ G224Box, 0 < f263 x)
    (h2 : ∀ x ∈ G231Box, 0 < f263 x) :
    ∀ x ∈ G223Box, 0 < f263 x := by
  intro x hx
  simp only [G223Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((565823419809 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G223Lo, G223Hi, G224Lo, G224Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((565823419809 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G223Lo, G223Hi, G231Lo, G231Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `238` (axis x4): box of `239` ∪ box of `240`. -/
noncomputable def G238Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000), (4 : ℝ)]
noncomputable def G238Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000)]
def G238Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G238Lo k) (G238Hi k)}

theorem glue238
    (h1 : ∀ x ∈ P117Box, 0 < f263 x)
    (h2 : ∀ x ∈ P118Box, 0 < f263 x) :
    ∀ x ∈ G238Box, 0 < f263 x := by
  intro x hx
  simp only [G238Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((565823419809 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G238Lo, G238Hi, P117LoR, P117HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((565823419809 : ℝ) / 128000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G238Lo, G238Hi, P118LoR, P118HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `237` (axis x6): box of `238` ∪ box of `241`. -/
noncomputable def G237Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000), (4 : ℝ)]
noncomputable def G237Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
def G237Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G237Lo k) (G237Hi k)}

theorem glue237
    (h1 : ∀ x ∈ G238Box, 0 < f263 x)
    (h2 : ∀ x ∈ P119Box, 0 < f263 x) :
    ∀ x ∈ G237Box, 0 < f263 x := by
  intro x hx
  simp only [G237Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G237Lo, G237Hi, G238Lo, G238Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G237Lo, G237Hi, P119LoR, P119HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `243` (axis x6): box of `244` ∪ box of `245`. -/
noncomputable def G243Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000), (4 : ℝ)]
noncomputable def G243Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((561653019809 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000)]
def G243Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G243Lo k) (G243Hi k)}

theorem glue243
    (h1 : ∀ x ∈ P120Box, 0 < f263 x)
    (h2 : ∀ x ∈ P121Box, 0 < f263 x) :
    ∀ x ∈ G243Box, 0 < f263 x := by
  intro x hx
  simp only [G243Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G243Lo, G243Hi, P120LoR, P120HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G243Lo, G243Hi, P121LoR, P121HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `242` (axis x5): box of `243` ∪ box of `246`. -/
noncomputable def G242Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000), (4 : ℝ)]
noncomputable def G242Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((144551006603 : ℝ) / 32000000000), ((272551006603 : ℝ) / 64000000000)]
def G242Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G242Lo k) (G242Hi k)}

theorem glue242
    (h1 : ∀ x ∈ G243Box, 0 < f263 x)
    (h2 : ∀ x ∈ P122Box, 0 < f263 x) :
    ∀ x ∈ G242Box, 0 < f263 x := by
  intro x hx
  simp only [G242Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((561653019809 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G242Lo, G242Hi, G243Lo, G243Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((561653019809 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G242Lo, G242Hi, P122LoR, P122HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `236` (axis x5): box of `237` ∪ box of `242`. -/
noncomputable def G236Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000), (4 : ℝ)]
noncomputable def G236Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((144551006603 : ℝ) / 32000000000), ((272551006603 : ℝ) / 64000000000)]
def G236Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G236Lo k) (G236Hi k)}

theorem glue236
    (h1 : ∀ x ∈ G237Box, 0 < f263 x)
    (h2 : ∀ x ∈ G242Box, 0 < f263 x) :
    ∀ x ∈ G236Box, 0 < f263 x := by
  intro x hx
  simp only [G236Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G236Lo, G236Hi, G237Lo, G237Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G236Lo, G236Hi, G242Lo, G242Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `222` (axis x5): box of `223` ∪ box of `236`. -/
noncomputable def G222Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G222Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((144551006603 : ℝ) / 32000000000), ((272551006603 : ℝ) / 64000000000)]
def G222Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G222Lo k) (G222Hi k)}

theorem glue222
    (h1 : ∀ x ∈ G223Box, 0 < f263 x)
    (h2 : ∀ x ∈ G236Box, 0 < f263 x) :
    ∀ x ∈ G222Box, 0 < f263 x := by
  intro x hx
  simp only [G222Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G222Lo, G222Hi, G223Lo, G223Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G222Lo, G222Hi, G236Lo, G236Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `250` (axis x4): box of `251` ∪ box of `252`. -/
noncomputable def G250Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G250Hi : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), ((528551006603 : ℝ) / 128000000000), ((528551006603 : ℝ) / 128000000000)]
def G250Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G250Lo k) (G250Hi k)}

theorem glue250
    (h1 : ∀ x ∈ P123Box, 0 < f263 x)
    (h2 : ∀ x ∈ P124Box, 0 < f263 x) :
    ∀ x ∈ G250Box, 0 < f263 x := by
  intro x hx
  simp only [G250Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((1495709582537 : ℝ) / 320000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G250Lo, G250Hi, P123LoR, P123HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((1495709582537 : ℝ) / 320000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G250Lo, G250Hi, P124LoR, P124HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `249` (axis x6): box of `250` ∪ box of `253`. -/
noncomputable def G249Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G249Hi : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), ((528551006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000)]
def G249Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G249Lo k) (G249Hi k)}

theorem glue249
    (h1 : ∀ x ∈ G250Box, 0 < f263 x)
    (h2 : ∀ x ∈ P125Box, 0 < f263 x) :
    ∀ x ∈ G249Box, 0 < f263 x := by
  intro x hx
  simp only [G249Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G249Lo, G249Hi, G250Lo, G250Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G249Lo, G249Hi, P125LoR, P125HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `255` (axis x6): box of `256` ∪ box of `257`. -/
noncomputable def G255Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((528551006603 : ℝ) / 128000000000), (4 : ℝ)]
noncomputable def G255Hi : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
def G255Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G255Lo k) (G255Hi k)}

theorem glue255
    (h1 : ∀ x ∈ P126Box, 0 < f263 x)
    (h2 : ∀ x ∈ P127Box, 0 < f263 x) :
    ∀ x ∈ G255Box, 0 < f263 x := by
  intro x hx
  simp only [G255Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G255Lo, G255Hi, P126LoR, P126HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G255Lo, G255Hi, P127LoR, P127HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `258` (axis x5): box of `259` ∪ box of `260`. -/
noncomputable def G258Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000), (4 : ℝ)]
noncomputable def G258Hi : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), ((144551006603 : ℝ) / 32000000000), ((272551006603 : ℝ) / 64000000000)]
def G258Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G258Lo k) (G258Hi k)}

theorem glue258
    (h1 : ∀ x ∈ P128Box, 0 < f263 x)
    (h2 : ∀ x ∈ P129Box, 0 < f263 x) :
    ∀ x ∈ G258Box, 0 < f263 x := by
  intro x hx
  simp only [G258Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((561653019809 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G258Lo, G258Hi, P128LoR, P128HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((561653019809 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G258Lo, G258Hi, P129LoR, P129HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `254` (axis x5): box of `255` ∪ box of `258`. -/
noncomputable def G254Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((528551006603 : ℝ) / 128000000000), (4 : ℝ)]
noncomputable def G254Hi : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), ((144551006603 : ℝ) / 32000000000), ((272551006603 : ℝ) / 64000000000)]
def G254Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G254Lo k) (G254Hi k)}

theorem glue254
    (h1 : ∀ x ∈ G255Box, 0 < f263 x)
    (h2 : ∀ x ∈ G258Box, 0 < f263 x) :
    ∀ x ∈ G254Box, 0 < f263 x := by
  intro x hx
  simp only [G254Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G254Lo, G254Hi, G255Lo, G255Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G254Lo, G254Hi, G258Lo, G258Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `248` (axis x5): box of `249` ∪ box of `254`. -/
noncomputable def G248Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G248Hi : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), ((144551006603 : ℝ) / 32000000000), ((272551006603 : ℝ) / 64000000000)]
def G248Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G248Lo k) (G248Hi k)}

theorem glue248
    (h1 : ∀ x ∈ G249Box, 0 < f263 x)
    (h2 : ∀ x ∈ G254Box, 0 < f263 x) :
    ∀ x ∈ G248Box, 0 < f263 x := by
  intro x hx
  simp only [G248Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G248Lo, G248Hi, G249Lo, G249Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G248Lo, G248Hi, G254Lo, G254Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `262` (axis x6): box of `263` ∪ box of `264`. -/
noncomputable def G262Lo : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G262Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((528551006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000)]
def G262Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G262Lo k) (G262Hi k)}

theorem glue262
    (h1 : ∀ x ∈ P130Box, 0 < f263 x)
    (h2 : ∀ x ∈ P131Box, 0 < f263 x) :
    ∀ x ∈ G262Box, 0 < f263 x := by
  intro x hx
  simp only [G262Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G262Lo, G262Hi, P130LoR, P130HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G262Lo, G262Hi, P131LoR, P131HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `267` (axis x5): box of `268` ∪ box of `269`. -/
noncomputable def G267Lo : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000), (4 : ℝ)]
noncomputable def G267Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((144551006603 : ℝ) / 32000000000), ((272551006603 : ℝ) / 64000000000)]
def G267Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G267Lo k) (G267Hi k)}

theorem glue267
    (h1 : ∀ x ∈ P133Box, 0 < f263 x)
    (h2 : ∀ x ∈ P134Box, 0 < f263 x) :
    ∀ x ∈ G267Box, 0 < f263 x := by
  intro x hx
  simp only [G267Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((561653019809 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G267Lo, G267Hi, P133LoR, P133HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((561653019809 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G267Lo, G267Hi, P134LoR, P134HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `265` (axis x5): box of `266` ∪ box of `267`. -/
noncomputable def G265Lo : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), ((528551006603 : ℝ) / 128000000000), (4 : ℝ)]
noncomputable def G265Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((144551006603 : ℝ) / 32000000000), ((272551006603 : ℝ) / 64000000000)]
def G265Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G265Lo k) (G265Hi k)}

theorem glue265
    (h1 : ∀ x ∈ P132Box, 0 < f263 x)
    (h2 : ∀ x ∈ G267Box, 0 < f263 x) :
    ∀ x ∈ G265Box, 0 < f263 x := by
  intro x hx
  simp only [G265Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G265Lo, G265Hi, P132LoR, P132HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G265Lo, G265Hi, G267Lo, G267Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `261` (axis x5): box of `262` ∪ box of `265`. -/
noncomputable def G261Lo : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G261Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((144551006603 : ℝ) / 32000000000), ((272551006603 : ℝ) / 64000000000)]
def G261Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G261Lo k) (G261Hi k)}

theorem glue261
    (h1 : ∀ x ∈ G262Box, 0 < f263 x)
    (h2 : ∀ x ∈ G265Box, 0 < f263 x) :
    ∀ x ∈ G261Box, 0 < f263 x := by
  intro x hx
  simp only [G261Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G261Lo, G261Hi, G262Lo, G262Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G261Lo, G261Hi, G265Lo, G265Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `247` (axis x4): box of `248` ∪ box of `261`. -/
noncomputable def G247Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G247Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((144551006603 : ℝ) / 32000000000), ((272551006603 : ℝ) / 64000000000)]
def G247Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G247Lo k) (G247Hi k)}

theorem glue247
    (h1 : ∀ x ∈ G248Box, 0 < f263 x)
    (h2 : ∀ x ∈ G261Box, 0 < f263 x) :
    ∀ x ∈ G247Box, 0 < f263 x := by
  intro x hx
  simp only [G247Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3072570198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G247Lo, G247Hi, G248Lo, G248Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3072570198089 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G247Lo, G247Hi, G261Lo, G261Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `221` (axis x4): box of `222` ∪ box of `247`. -/
noncomputable def G221Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G221Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((144551006603 : ℝ) / 32000000000), ((272551006603 : ℝ) / 64000000000)]
def G221Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G221Lo k) (G221Hi k)}

theorem glue221
    (h1 : ∀ x ∈ G222Box, 0 < f263 x)
    (h2 : ∀ x ∈ G247Box, 0 < f263 x) :
    ∀ x ∈ G221Box, 0 < f263 x := by
  intro x hx
  simp only [G221Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((2910268132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G221Lo, G221Hi, G222Lo, G222Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2910268132059 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G221Lo, G221Hi, G247Lo, G247Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `273` (axis x6): box of `274` ∪ box of `275`. -/
noncomputable def G273Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G273Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((528551006603 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000)]
def G273Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G273Lo k) (G273Hi k)}

theorem glue273
    (h1 : ∀ x ∈ P135Box, 0 < f263 x)
    (h2 : ∀ x ∈ P136Box, 0 < f263 x) :
    ∀ x ∈ G273Box, 0 < f263 x := by
  intro x hx
  simp only [G273Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((561653019809 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G273Lo, G273Hi, P135LoR, P135HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((561653019809 : ℝ) / 128000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G273Lo, G273Hi, P136LoR, P136HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `278` (axis x5): box of `279` ∪ box of `280`. -/
noncomputable def G278Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G278Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((144551006603 : ℝ) / 32000000000), ((2891020132059 : ℝ) / 640000000000)]
def G278Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G278Lo k) (G278Hi k)}

theorem glue278
    (h1 : ∀ x ∈ P138Box, 0 < f263 x)
    (h2 : ∀ x ∈ P139Box, 0 < f263 x) :
    ∀ x ∈ G278Box, 0 < f263 x := by
  intro x hx
  simp only [G278Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((561653019809 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G278Lo, G278Hi, P138LoR, P138HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((561653019809 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G278Lo, G278Hi, P139LoR, P139HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `276` (axis x5): box of `277` ∪ box of `278`. -/
noncomputable def G276Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G276Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((144551006603 : ℝ) / 32000000000), ((2891020132059 : ℝ) / 640000000000)]
def G276Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G276Lo k) (G276Hi k)}

theorem glue276
    (h1 : ∀ x ∈ P137Box, 0 < f263 x)
    (h2 : ∀ x ∈ G278Box, 0 < f263 x) :
    ∀ x ∈ G276Box, 0 < f263 x := by
  intro x hx
  simp only [G276Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G276Lo, G276Hi, P137LoR, P137HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G276Lo, G276Hi, G278Lo, G278Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `272` (axis x5): box of `273` ∪ box of `276`. -/
noncomputable def G272Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G272Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((144551006603 : ℝ) / 32000000000), ((2891020132059 : ℝ) / 640000000000)]
def G272Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G272Lo k) (G272Hi k)}

theorem glue272
    (h1 : ∀ x ∈ G273Box, 0 < f263 x)
    (h2 : ∀ x ∈ G276Box, 0 < f263 x) :
    ∀ x ∈ G272Box, 0 < f263 x := by
  intro x hx
  simp only [G272Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G272Lo, G272Hi, G273Lo, G273Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G272Lo, G272Hi, G276Lo, G276Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `284` (axis x5): box of `285` ∪ box of `286`. -/
noncomputable def G284Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G284Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((144551006603 : ℝ) / 32000000000), ((3056530198089 : ℝ) / 640000000000)]
def G284Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G284Lo k) (G284Hi k)}

theorem glue284
    (h1 : ∀ x ∈ P141Box, 0 < f263 x)
    (h2 : ∀ x ∈ P142Box, 0 < f263 x) :
    ∀ x ∈ G284Box, 0 < f263 x := by
  intro x hx
  simp only [G284Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G284Lo, G284Hi, P141LoR, P141HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G284Lo, G284Hi, P142LoR, P142HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `282` (axis x5): box of `283` ∪ box of `284`. -/
noncomputable def G282Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), (4 : ℝ), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G282Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((144551006603 : ℝ) / 32000000000), ((3056530198089 : ℝ) / 640000000000)]
def G282Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G282Lo k) (G282Hi k)}

theorem glue282
    (h1 : ∀ x ∈ P140Box, 0 < f263 x)
    (h2 : ∀ x ∈ G284Box, 0 < f263 x) :
    ∀ x ∈ G282Box, 0 < f263 x := by
  intro x hx
  simp only [G282Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G282Lo, G282Hi, P140LoR, P140HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G282Lo, G282Hi, G284Lo, G284Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `289` (axis x5): box of `290` ∪ box of `291`. -/
noncomputable def G289Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), ((528551006603 : ℝ) / 128000000000), ((3056530198089 : ℝ) / 640000000000)]
noncomputable def G289Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((144551006603 : ℝ) / 32000000000), ((1611020132059 : ℝ) / 320000000000)]
def G289Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G289Lo k) (G289Hi k)}

theorem glue289
    (h1 : ∀ x ∈ P144Box, 0 < f263 x)
    (h2 : ∀ x ∈ P145Box, 0 < f263 x) :
    ∀ x ∈ G289Box, 0 < f263 x := by
  intro x hx
  simp only [G289Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G289Lo, G289Hi, P144LoR, P144HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G289Lo, G289Hi, P145LoR, P145HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `287` (axis x5): box of `288` ∪ box of `289`. -/
noncomputable def G287Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), (4 : ℝ), ((3056530198089 : ℝ) / 640000000000)]
noncomputable def G287Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((144551006603 : ℝ) / 32000000000), ((1611020132059 : ℝ) / 320000000000)]
def G287Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G287Lo k) (G287Hi k)}

theorem glue287
    (h1 : ∀ x ∈ P143Box, 0 < f263 x)
    (h2 : ∀ x ∈ G289Box, 0 < f263 x) :
    ∀ x ∈ G287Box, 0 < f263 x := by
  intro x hx
  simp only [G287Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G287Lo, G287Hi, P143LoR, P143HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G287Lo, G287Hi, G289Lo, G289Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `281` (axis x6): box of `282` ∪ box of `287`. -/
noncomputable def G281Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), (4 : ℝ), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G281Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((144551006603 : ℝ) / 32000000000), ((1611020132059 : ℝ) / 320000000000)]
def G281Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G281Lo k) (G281Hi k)}

theorem glue281
    (h1 : ∀ x ∈ G282Box, 0 < f263 x)
    (h2 : ∀ x ∈ G287Box, 0 < f263 x) :
    ∀ x ∈ G281Box, 0 < f263 x := by
  intro x hx
  simp only [G281Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G281Lo, G281Hi, G282Lo, G282Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G281Lo, G281Hi, G287Lo, G287Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `271` (axis x6): box of `272` ∪ box of `281`. -/
noncomputable def G271Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G271Hi : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((144551006603 : ℝ) / 32000000000), ((1611020132059 : ℝ) / 320000000000)]
def G271Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G271Lo k) (G271Hi k)}

theorem glue271
    (h1 : ∀ x ∈ G272Box, 0 < f263 x)
    (h2 : ∀ x ∈ G281Box, 0 < f263 x) :
    ∀ x ∈ G271Box, 0 < f263 x := by
  intro x hx
  simp only [G271Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G271Lo, G271Hi, G272Lo, G272Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G271Lo, G271Hi, G281Lo, G281Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `295` (axis x5): box of `296` ∪ box of `297`. -/
noncomputable def G295Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G295Hi : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000), ((2891020132059 : ℝ) / 640000000000)]
def G295Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G295Lo k) (G295Hi k)}

theorem glue295
    (h1 : ∀ x ∈ P146Box, 0 < f263 x)
    (h2 : ∀ x ∈ P147Box, 0 < f263 x) :
    ∀ x ∈ G295Box, 0 < f263 x := by
  intro x hx
  simp only [G295Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G295Lo, G295Hi, P146LoR, P146HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G295Lo, G295Hi, P147LoR, P147HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `298` (axis x6): box of `299` ∪ box of `300`. -/
noncomputable def G298Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), (4 : ℝ), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G298Hi : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000)]
def G298Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G298Lo k) (G298Hi k)}

theorem glue298
    (h1 : ∀ x ∈ P148Box, 0 < f263 x)
    (h2 : ∀ x ∈ P149Box, 0 < f263 x) :
    ∀ x ∈ G298Box, 0 < f263 x := by
  intro x hx
  simp only [G298Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G298Lo, G298Hi, P148LoR, P148HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G298Lo, G298Hi, P149LoR, P149HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `294` (axis x6): box of `295` ∪ box of `298`. -/
noncomputable def G294Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G294Hi : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000)]
def G294Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G294Lo k) (G294Hi k)}

theorem glue294
    (h1 : ∀ x ∈ G295Box, 0 < f263 x)
    (h2 : ∀ x ∈ G298Box, 0 < f263 x) :
    ∀ x ∈ G294Box, 0 < f263 x := by
  intro x hx
  simp only [G294Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G294Lo, G294Hi, G295Lo, G295Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G294Lo, G294Hi, G298Lo, G298Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `303` (axis x6): box of `304` ∪ box of `305`. -/
noncomputable def G303Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G303Hi : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), ((144551006603 : ℝ) / 32000000000), ((1611020132059 : ℝ) / 320000000000)]
def G303Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G303Lo k) (G303Hi k)}

theorem glue303
    (h1 : ∀ x ∈ P151Box, 0 < f263 x)
    (h2 : ∀ x ∈ P152Box, 0 < f263 x) :
    ∀ x ∈ G303Box, 0 < f263 x := by
  intro x hx
  simp only [G303Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G303Lo, G303Hi, P151LoR, P151HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G303Lo, G303Hi, P152LoR, P152HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `301` (axis x6): box of `302` ∪ box of `303`. -/
noncomputable def G301Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G301Hi : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), ((144551006603 : ℝ) / 32000000000), ((1611020132059 : ℝ) / 320000000000)]
def G301Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G301Lo k) (G301Hi k)}

theorem glue301
    (h1 : ∀ x ∈ P150Box, 0 < f263 x)
    (h2 : ∀ x ∈ G303Box, 0 < f263 x) :
    ∀ x ∈ G301Box, 0 < f263 x := by
  intro x hx
  simp only [G301Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G301Lo, G301Hi, P150LoR, P150HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G301Lo, G301Hi, G303Lo, G303Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `293` (axis x5): box of `294` ∪ box of `301`. -/
noncomputable def G293Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G293Hi : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), ((144551006603 : ℝ) / 32000000000), ((1611020132059 : ℝ) / 320000000000)]
def G293Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G293Lo k) (G293Hi k)}

theorem glue293
    (h1 : ∀ x ∈ G294Box, 0 < f263 x)
    (h2 : ∀ x ∈ G301Box, 0 < f263 x) :
    ∀ x ∈ G293Box, 0 < f263 x := by
  intro x hx
  simp only [G293Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G293Lo, G293Hi, G294Lo, G294Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G293Lo, G293Hi, G301Lo, G301Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `308` (axis x5): box of `309` ∪ box of `310`. -/
noncomputable def G308Lo : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G308Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((272551006603 : ℝ) / 64000000000), ((2891020132059 : ℝ) / 640000000000)]
def G308Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G308Lo k) (G308Hi k)}

theorem glue308
    (h1 : ∀ x ∈ P153Box, 0 < f263 x)
    (h2 : ∀ x ∈ P154Box, 0 < f263 x) :
    ∀ x ∈ G308Box, 0 < f263 x := by
  intro x hx
  simp only [G308Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((528551006603 : ℝ) / 128000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G308Lo, G308Hi, P153LoR, P153HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((528551006603 : ℝ) / 128000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G308Lo, G308Hi, P154LoR, P154HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `311` (axis x6): box of `312` ∪ box of `313`. -/
noncomputable def G311Lo : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), (4 : ℝ), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G311Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((272551006603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000)]
def G311Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G311Lo k) (G311Hi k)}

theorem glue311
    (h1 : ∀ x ∈ P155Box, 0 < f263 x)
    (h2 : ∀ x ∈ P156Box, 0 < f263 x) :
    ∀ x ∈ G311Box, 0 < f263 x := by
  intro x hx
  simp only [G311Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G311Lo, G311Hi, P155LoR, P155HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G311Lo, G311Hi, P156LoR, P156HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `307` (axis x6): box of `308` ∪ box of `311`. -/
noncomputable def G307Lo : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G307Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((272551006603 : ℝ) / 64000000000), ((1611020132059 : ℝ) / 320000000000)]
def G307Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G307Lo k) (G307Hi k)}

theorem glue307
    (h1 : ∀ x ∈ G308Box, 0 < f263 x)
    (h2 : ∀ x ∈ G311Box, 0 < f263 x) :
    ∀ x ∈ G307Box, 0 < f263 x := by
  intro x hx
  simp only [G307Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G307Lo, G307Hi, G308Lo, G308Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G307Lo, G307Hi, G311Lo, G311Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `316` (axis x6): box of `317` ∪ box of `318`. -/
noncomputable def G316Lo : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000), ((2891020132059 : ℝ) / 640000000000)]
noncomputable def G316Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((144551006603 : ℝ) / 32000000000), ((1611020132059 : ℝ) / 320000000000)]
def G316Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G316Lo k) (G316Hi k)}

theorem glue316
    (h1 : ∀ x ∈ P158Box, 0 < f263 x)
    (h2 : ∀ x ∈ P159Box, 0 < f263 x) :
    ∀ x ∈ G316Box, 0 < f263 x := by
  intro x hx
  simp only [G316Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((3056530198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G316Lo, G316Hi, P158LoR, P158HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3056530198089 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G316Lo, G316Hi, P159LoR, P159HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `314` (axis x6): box of `315` ∪ box of `316`. -/
noncomputable def G314Lo : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), ((272551006603 : ℝ) / 64000000000), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G314Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((144551006603 : ℝ) / 32000000000), ((1611020132059 : ℝ) / 320000000000)]
def G314Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G314Lo k) (G314Hi k)}

theorem glue314
    (h1 : ∀ x ∈ P157Box, 0 < f263 x)
    (h2 : ∀ x ∈ G316Box, 0 < f263 x) :
    ∀ x ∈ G314Box, 0 < f263 x := by
  intro x hx
  simp only [G314Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((2891020132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G314Lo, G314Hi, P157LoR, P157HiR,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2891020132059 : ℝ) / 640000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G314Lo, G314Hi, G316Lo, G316Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `306` (axis x5): box of `307` ∪ box of `314`. -/
noncomputable def G306Lo : Fin 3 → ℝ := ![((3072570198089 : ℝ) / 640000000000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G306Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((144551006603 : ℝ) / 32000000000), ((1611020132059 : ℝ) / 320000000000)]
def G306Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G306Lo k) (G306Hi k)}

theorem glue306
    (h1 : ∀ x ∈ G307Box, 0 < f263 x)
    (h2 : ∀ x ∈ G314Box, 0 < f263 x) :
    ∀ x ∈ G306Box, 0 < f263 x := by
  intro x hx
  simp only [G306Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 1 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G306Lo, G306Hi, G307Lo, G307Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 1 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G306Lo, G306Hi, G314Lo, G314Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `292` (axis x4): box of `293` ∪ box of `306`. -/
noncomputable def G292Lo : Fin 3 → ℝ := ![((2910268132059 : ℝ) / 640000000000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G292Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((144551006603 : ℝ) / 32000000000), ((1611020132059 : ℝ) / 320000000000)]
def G292Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G292Lo k) (G292Hi k)}

theorem glue292
    (h1 : ∀ x ∈ G293Box, 0 < f263 x)
    (h2 : ∀ x ∈ G306Box, 0 < f263 x) :
    ∀ x ∈ G292Box, 0 < f263 x := by
  intro x hx
  simp only [G292Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((3072570198089 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G292Lo, G292Hi, G293Lo, G293Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((3072570198089 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G292Lo, G292Hi, G306Lo, G306Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `270` (axis x4): box of `271` ∪ box of `292`. -/
noncomputable def G270Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), (4 : ℝ), ((272551006603 : ℝ) / 64000000000)]
noncomputable def G270Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((144551006603 : ℝ) / 32000000000), ((1611020132059 : ℝ) / 320000000000)]
def G270Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G270Lo k) (G270Hi k)}

theorem glue270
    (h1 : ∀ x ∈ G271Box, 0 < f263 x)
    (h2 : ∀ x ∈ G292Box, 0 < f263 x) :
    ∀ x ∈ G270Box, 0 < f263 x := by
  intro x hx
  simp only [G270Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((2910268132059 : ℝ) / 640000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G270Lo, G270Hi, G271Lo, G271Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((2910268132059 : ℝ) / 640000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G270Lo, G270Hi, G292Lo, G292Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `220` (axis x6): box of `221` ∪ box of `270`. -/
noncomputable def G220Lo : Fin 3 → ℝ := ![((274796606603 : ℝ) / 64000000000), (4 : ℝ), (4 : ℝ)]
noncomputable def G220Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((144551006603 : ℝ) / 32000000000), ((1611020132059 : ℝ) / 320000000000)]
def G220Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G220Lo k) (G220Hi k)}

theorem glue220
    (h1 : ∀ x ∈ G221Box, 0 < f263 x)
    (h2 : ∀ x ∈ G270Box, 0 < f263 x) :
    ∀ x ∈ G220Box, 0 < f263 x := by
  intro x hx
  simp only [G220Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 2 ≤ ((272551006603 : ℝ) / 64000000000)
  · refine h1 x ?_
    intro k
    have hk := hx k
    fin_cases k <;>
      simp only [G220Lo, G220Hi, G221Lo, G221Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc
  · refine h2 x ?_
    intro k
    have hk := hx k
    have hc' : ((272551006603 : ℝ) / 64000000000) ≤ x 2 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G220Lo, G220Hi, G270Lo, G270Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- glue `0` (axis x4): box of `1` ∪ box of `220`. -/
noncomputable def G0Lo : Fin 3 → ℝ := ![((40401 : ℝ) / 10000), (4 : ℝ), (4 : ℝ)]
noncomputable def G0Hi : Fin 3 → ℝ := ![((1617436132059 : ℝ) / 320000000000), ((144551006603 : ℝ) / 32000000000), ((1611020132059 : ℝ) / 320000000000)]
def G0Box : Set (Fin 3 → ℝ) := {x | ∀ k, x k ∈ Set.Icc (G0Lo k) (G0Hi k)}

theorem glue0
    (h1 : ∀ x ∈ G1Box, 0 < f263 x)
    (h2 : ∀ x ∈ G220Box, 0 < f263 x) :
    ∀ x ∈ G0Box, 0 < f263 x := by
  intro x hx
  simp only [G0Box, Set.mem_setOf_eq] at hx
  by_cases hc : x 0 ≤ ((274796606603 : ℝ) / 64000000000)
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
    have hc' : ((274796606603 : ℝ) / 64000000000) ≤ x 0 := le_of_lt (not_le.mp hc)
    fin_cases k <;>
      simp only [G0Lo, G0Hi, G220Lo, G220Hi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Set.mem_Icc] at hk ⊢ <;>
      norm_num at hk ⊢ <;> constructor <;> first | linarith | exact hc'


/-- **The whole tree**: `0 < f263` on the cell root box
(160 pass leaves + 159 glue, applied bottom-up). -/
theorem cell7_root  : ∀ x ∈ G0Box, 0 < f263 x :=
  glue0 (glue1 (glue2 (glue3 (glue4 (glue5 (glue6 (glue7 (glue8 (P0leaf) (P1leaf)) (P2leaf)) (glue12 (glue13 (P3leaf) (P4leaf)) (glue16 (P5leaf) (P6leaf)))) (glue19 (glue20 (glue21 (glue22 (P7leaf) (P8leaf)) (P9leaf)) (P10leaf)) (glue27 (glue28 (glue29 (P11leaf) (P12leaf)) (P13leaf)) (P14leaf)))) (glue34 (glue35 (glue36 (glue37 (P15leaf) (P16leaf)) (glue40 (P17leaf) (P18leaf))) (glue43 (P19leaf) (P20leaf))) (glue46 (glue47 (glue48 (P21leaf) (P22leaf)) (P23leaf)) (glue52 (P24leaf) (P25leaf))))) (glue55 (glue56 (glue57 (glue58 (glue59 (P26leaf) (P27leaf)) (P28leaf)) (glue63 (P29leaf) (P30leaf))) (glue66 (P31leaf) (P32leaf))) (glue69 (glue70 (glue71 (P33leaf) (P34leaf)) (P35leaf)) (glue75 (P36leaf) (P37leaf))))) (glue78 (glue79 (glue80 (glue81 (glue82 (P38leaf) (P39leaf)) (P40leaf)) (glue86 (glue87 (P41leaf) (P42leaf)) (glue90 (P43leaf) (P44leaf)))) (glue93 (glue94 (glue95 (P45leaf) (P46leaf)) (P47leaf)) (glue99 (glue100 (P48leaf) (P49leaf)) (P50leaf)))) (glue104 (glue105 (glue106 (glue107 (glue108 (P51leaf) (P52leaf)) (P53leaf)) (glue112 (glue113 (P54leaf) (P55leaf)) (glue116 (P56leaf) (P57leaf)))) (glue119 (glue120 (glue121 (P58leaf) (P59leaf)) (P60leaf)) (P61leaf))) (glue126 (glue127 (glue128 (glue129 (P62leaf) (P63leaf)) (P64leaf)) (P65leaf)) (glue134 (P66leaf) (P67leaf)))))) (glue137 (glue138 (glue139 (glue140 (glue141 (glue142 (P68leaf) (P69leaf)) (P70leaf)) (glue146 (glue147 (P71leaf) (P72leaf)) (glue150 (P73leaf) (P74leaf)))) (glue153 (glue154 (glue155 (P75leaf) (P76leaf)) (P77leaf)) (P78leaf))) (glue160 (glue161 (glue162 (glue163 (glue164 (P79leaf) (P80leaf)) (P81leaf)) (P82leaf)) (glue169 (P83leaf) (P84leaf))) (glue172 (glue173 (P85leaf) (P86leaf)) (glue176 (P87leaf) (glue178 (P88leaf) (P89leaf)))))) (glue181 (glue182 (glue183 (glue184 (glue185 (P90leaf) (P91leaf)) (P92leaf)) (P93leaf)) (glue190 (glue191 (glue192 (P94leaf) (P95leaf)) (P96leaf)) (glue196 (glue197 (P97leaf) (P98leaf)) (P99leaf)))) (glue201 (glue202 (glue203 (P100leaf) (P101leaf)) (glue206 (glue207 (P102leaf) (P103leaf)) (glue210 (P104leaf) (P105leaf)))) (glue213 (glue214 (P106leaf) (P107leaf)) (glue217 (P108leaf) (P109leaf))))))) (glue220 (glue221 (glue222 (glue223 (glue224 (glue225 (glue226 (P110leaf) (P111leaf)) (P112leaf)) (P113leaf)) (glue231 (glue232 (P114leaf) (P115leaf)) (P116leaf))) (glue236 (glue237 (glue238 (P117leaf) (P118leaf)) (P119leaf)) (glue242 (glue243 (P120leaf) (P121leaf)) (P122leaf)))) (glue247 (glue248 (glue249 (glue250 (P123leaf) (P124leaf)) (P125leaf)) (glue254 (glue255 (P126leaf) (P127leaf)) (glue258 (P128leaf) (P129leaf)))) (glue261 (glue262 (P130leaf) (P131leaf)) (glue265 (P132leaf) (glue267 (P133leaf) (P134leaf)))))) (glue270 (glue271 (glue272 (glue273 (P135leaf) (P136leaf)) (glue276 (P137leaf) (glue278 (P138leaf) (P139leaf)))) (glue281 (glue282 (P140leaf) (glue284 (P141leaf) (P142leaf))) (glue287 (P143leaf) (glue289 (P144leaf) (P145leaf))))) (glue292 (glue293 (glue294 (glue295 (P146leaf) (P147leaf)) (glue298 (P148leaf) (P149leaf))) (glue301 (P150leaf) (glue303 (P151leaf) (P152leaf)))) (glue306 (glue307 (glue308 (P153leaf) (P154leaf)) (glue311 (P155leaf) (P156leaf))) (glue314 (P157leaf) (glue316 (P158leaf) (P159leaf)))))))

#print axioms cell7_root

/-- **The tree in the bank-reduction `hcell` shape** (the same literals). -/
theorem cell7_hcell  : ∀ x : Fin 3 → ℝ,
    x 0 ∈ Set.Icc (((40401 : ℝ) / 10000)) (((1617436132059 : ℝ) / 320000000000)) ∧
    x 1 ∈ Set.Icc ((4 : ℝ)) (((144551006603 : ℝ) / 32000000000)) ∧
    x 2 ∈ Set.Icc ((4 : ℝ)) (((1611020132059 : ℝ) / 320000000000)) →
    0 < f263 x := by
  intro x hx
  refine cell7_root  x ?_
  intro k
  fin_cases k
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2

#print axioms cell7_hcell


end Wt0Sib.C7
end Kepler.Text.TaylorSecond
