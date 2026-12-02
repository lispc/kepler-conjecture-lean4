/-
Kepler.Text.TaylorCert.OxSliceValid0 — lane `taylor-cert-oxfamily-ext-w1` (2026-12-02).

**Ox `vol_t` slice: `ValidA` for leaves 0..3.**  Imports the shared DAG,
literal hints, certificates and checker decisions from `OxSlice`; this module
contains only the semantic glue (`stdStep`, `s1check_sound`) and the per-leaf
`ValidA` results.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.OxSlice

namespace Kepler.Text.TaylorCert
namespace OxSliceValid0

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dZeroI)
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorCert
open Kepler.Text.TaylorCert.OxSlice

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-! ## Generic glue -/

/-- Fold existence from a `Nat` length (avoids `Jet` decidable equality). -/
theorem fold_exists_len {n : Nat} (cert : NLICert n) {m : Nat}
    (h : (Fold (evalStep cert) cert.nodes []).map List.length = some (m + 1)) :
    ∃ root rest, Fold (evalStep cert) cert.nodes [] = some (root :: rest) := by
  cases hf : Fold (evalStep cert) cert.nodes [] with
  | none => simp only [hf, Option.map_none] at h; exact absurd h (by simp)
  | some acc =>
    rw [hf, Option.map_some, Option.some.injEq] at h
    cases acc with
    | nil => simp at h
    | cons r rs => exact ⟨r, rs, rfl⟩

theorem map_fst_zip_len {α β : Type} :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length →
      (l₁.zip l₂).map Prod.fst = l₁
  | [], [], _ => rfl
  | [], _ :: _, h => by
      simp only [List.length_nil, List.length_cons] at h; omega
  | _ :: _, [], h => by
      simp only [List.length_nil, List.length_cons] at h; omega
  | a :: as, b :: bs, h => by
      simp only [List.zip_cons_cons, List.map_cons]
      rw [map_fst_zip_len as bs (by simp only [List.length_cons] at h; omega)]

theorem map_snd_zip_len {α β : Type} :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length →
      (l₁.zip l₂).map Prod.snd = l₂
  | [], [], _ => rfl
  | [], _ :: _, h => by
      simp only [List.length_nil, List.length_cons] at h; omega
  | _ :: _, [], h => by
      simp only [List.length_nil, List.length_cons] at h; omega
  | a :: as, b :: bs, h => by
      simp only [List.zip_cons_cons, List.map_cons]
      rw [map_snd_zip_len as bs (by simp only [List.length_cons] at h; omega)]

theorem idxGetG_head {α : Type} (x : α) (l : List α) :
    idxGetG (x :: l) l.length = some x := by
  rw [idxGetG_cons]
  rw [if_neg (by omega)]

def oxPre (nd : NNode 6) : Bool := nodeOK nd && decide (nd.op ≤ 6)

theorem oxNodesPre : oxNodes.all oxPre = true := by decide

theorem oxStepAgree (cert : NLICert 6) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode 6) (X : Jet 6),
      oxPre nd = true → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, stdStep cert ctx prev nd = some S ∧ S.X = X := by
  intro prev nd X hp h
  have hok : nodeOK nd = true := (Bool.and_eq_true_iff.mp hp).1
  have hop : nd.op ≤ 6 := of_decide_eq_true (Bool.and_eq_true_iff.mp hp).2
  exact stdStep_sound cert ctx prev nd X hok hop h


def oxB0 : Box 6 := ⟨oxLo0, oxHi0⟩
def oxCC0 : Fin 6 → ℝ := fun i => (oxCq0 i).toQ
def oxWC0 : Fin 6 → ℚ := fun i => (oxWq0 i).toQ

theorem oxMem0 : oxCC0 ∈ oxB0.toSet := by
  intro i
  fin_cases i <;> norm_num [oxCC0, oxB0, oxLo0, oxHi0, oxCq0, QR.toQ]

theorem oxWidth0 (i : Fin 6) : (oxB0.width oxCq0 i).toQ ≤ (oxWq0 i).toQ := by
  fin_cases i <;> norm_num [oxB0, oxLo0, oxHi0, oxCq0, oxWq0, Box.width,
    QR.max, QR.le, QR.sub, QR.toQ]

noncomputable def oxCtx0 : NLCtx oxCert0 where
  D := oxB0.toSet
  c := oxCC0
  wQ := oxWC0
  hc := oxMem0
  hcdef := rfl
  hW := by intro i; rfl
  hconv := by
    intro x hx t ht
    exact oxB0.convex_combo hx oxMem0 t ht
  hw := by
    intro x hx i
    have h1 := oxB0.abs_sub_le_width (c := oxCq0) hx i
    have h2 : ((oxB0.width oxCq0 i).toQ : ℝ) ≤ (oxWC0 i : ℝ) := by
      exact_mod_cast oxWidth0 i
    exact le_trans h1 h2

def oxData0 (root : Jet 6) : AffineData 6 where
  c := oxCq0
  w := oxWq0
  fint := root.v
  gint := root.g
  Hint := root.e

/-- **Slice leaf 0**: `ValidA` for the subtree root, `h_mem` from the S1
checker over the literal hints. -/
theorem oxValid0 : ∃ f, ValidA f oxB0 (oxData0 oxRoot) := by
  obtain ⟨root, rest, hfold⟩ := fold_exists_len oxCert0 oxFoldLen0
  have hpre : ∀ nd ∈ oxNodes, oxPre nd = true :=
    fun nd hnd => List.all_eq_true.mp oxNodesPre nd hnd
  obtain ⟨preS, hpreS, _hmap⟩ :=
    fold_sound (evalStep oxCert0) (stdStep oxCert0 oxCtx0) oxPre
      (fun prev nd X hp h => oxStepAgree oxCert0 oxCtx0 prev nd X hp h)
      oxNodes [] [] hpre rfl (root :: rest) hfold
  have hmapF : oxTrace.map (·.1) = oxNodes :=
    map_fst_zip_len _ _ (by decide)
  have hmapS : oxTrace.map (·.2) = oxHints :=
    map_snd_zip_len _ _ (by decide)
  have hfoldS : Fold (stdStep oxCert0 oxCtx0) (oxTrace.map (·.1)) [] = some preS := by
    rw [hmapF]; exact hpreS
  obtain ⟨preD', hpreD', _hlenD', hen'⟩ :=
    s1check_sound oxCert0 oxCtx0 (stdStep oxCert0 oxCtx0)
      (fun preS preD nd R Z S hen hrule hS hcov =>
        s1step_std oxCert0 oxCtx0 hen hrule hS hcov)
      oxTrace [] [] (by rfl)
      (by intro a A' A h1 _; simp only [idxGetG, nthOptG] at h1; cases h1)
      oxCheck0 preS hfoldS
  have hlenS : preS.length = 93 := by
    have h := Fold_length (stdStep oxCert0 oxCtx0) oxNodes [] preS hpreS
    simp only [List.length_nil] at h
    rw [h]
    decide
  cases preS with
  | nil => simp at hlenS
  | cons A' restS =>
    have hlenR : restS.length = 92 := by
      simp only [List.length_cons] at hlenS; omega
    have hA' : idxGetG (A' :: restS) 92 = some A' := by
      rw [show (92 : Nat) = restS.length from hlenR.symm]
      exact idxGetG_head A' restS
    have hroot : idxGetG preD' 92 = some oxRoot := by
      rw [hpreD', hmapS]
      simp only [List.append_nil]
      rfl
    have henR := hen' 92 A' oxRoot hA' hroot
    exact ⟨A'.f, henR.v_mem, henR.g_mem, henR.e_mem, henR.diff2⟩


def oxB1 : Box 6 := ⟨oxLo1, oxHi1⟩
def oxCC1 : Fin 6 → ℝ := fun i => (oxCq1 i).toQ
def oxWC1 : Fin 6 → ℚ := fun i => (oxWq1 i).toQ

theorem oxMem1 : oxCC1 ∈ oxB1.toSet := by
  intro i
  fin_cases i <;> norm_num [oxCC1, oxB1, oxLo1, oxHi1, oxCq1, QR.toQ]

theorem oxWidth1 (i : Fin 6) : (oxB1.width oxCq1 i).toQ ≤ (oxWq1 i).toQ := by
  fin_cases i <;> norm_num [oxB1, oxLo1, oxHi1, oxCq1, oxWq1, Box.width,
    QR.max, QR.le, QR.sub, QR.toQ]

noncomputable def oxCtx1 : NLCtx oxCert1 where
  D := oxB1.toSet
  c := oxCC1
  wQ := oxWC1
  hc := oxMem1
  hcdef := rfl
  hW := by intro i; rfl
  hconv := by
    intro x hx t ht
    exact oxB1.convex_combo hx oxMem1 t ht
  hw := by
    intro x hx i
    have h1 := oxB1.abs_sub_le_width (c := oxCq1) hx i
    have h2 : ((oxB1.width oxCq1 i).toQ : ℝ) ≤ (oxWC1 i : ℝ) := by
      exact_mod_cast oxWidth1 i
    exact le_trans h1 h2

def oxData1 (root : Jet 6) : AffineData 6 where
  c := oxCq1
  w := oxWq1
  fint := root.v
  gint := root.g
  Hint := root.e

/-- **Slice leaf 1**: `ValidA` for the subtree root, `h_mem` from the S1
checker over the literal hints. -/
theorem oxValid1 : ∃ f, ValidA f oxB1 (oxData1 oxRoot) := by
  obtain ⟨root, rest, hfold⟩ := fold_exists_len oxCert1 oxFoldLen1
  have hpre : ∀ nd ∈ oxNodes, oxPre nd = true :=
    fun nd hnd => List.all_eq_true.mp oxNodesPre nd hnd
  obtain ⟨preS, hpreS, _hmap⟩ :=
    fold_sound (evalStep oxCert1) (stdStep oxCert1 oxCtx1) oxPre
      (fun prev nd X hp h => oxStepAgree oxCert1 oxCtx1 prev nd X hp h)
      oxNodes [] [] hpre rfl (root :: rest) hfold
  have hmapF : oxTrace.map (·.1) = oxNodes :=
    map_fst_zip_len _ _ (by decide)
  have hmapS : oxTrace.map (·.2) = oxHints :=
    map_snd_zip_len _ _ (by decide)
  have hfoldS : Fold (stdStep oxCert1 oxCtx1) (oxTrace.map (·.1)) [] = some preS := by
    rw [hmapF]; exact hpreS
  obtain ⟨preD', hpreD', _hlenD', hen'⟩ :=
    s1check_sound oxCert1 oxCtx1 (stdStep oxCert1 oxCtx1)
      (fun preS preD nd R Z S hen hrule hS hcov =>
        s1step_std oxCert1 oxCtx1 hen hrule hS hcov)
      oxTrace [] [] (by rfl)
      (by intro a A' A h1 _; simp only [idxGetG, nthOptG] at h1; cases h1)
      oxCheck1 preS hfoldS
  have hlenS : preS.length = 93 := by
    have h := Fold_length (stdStep oxCert1 oxCtx1) oxNodes [] preS hpreS
    simp only [List.length_nil] at h
    rw [h]
    decide
  cases preS with
  | nil => simp at hlenS
  | cons A' restS =>
    have hlenR : restS.length = 92 := by
      simp only [List.length_cons] at hlenS; omega
    have hA' : idxGetG (A' :: restS) 92 = some A' := by
      rw [show (92 : Nat) = restS.length from hlenR.symm]
      exact idxGetG_head A' restS
    have hroot : idxGetG preD' 92 = some oxRoot := by
      rw [hpreD', hmapS]
      simp only [List.append_nil]
      rfl
    have henR := hen' 92 A' oxRoot hA' hroot
    exact ⟨A'.f, henR.v_mem, henR.g_mem, henR.e_mem, henR.diff2⟩


def oxB2 : Box 6 := ⟨oxLo2, oxHi2⟩
def oxCC2 : Fin 6 → ℝ := fun i => (oxCq2 i).toQ
def oxWC2 : Fin 6 → ℚ := fun i => (oxWq2 i).toQ

theorem oxMem2 : oxCC2 ∈ oxB2.toSet := by
  intro i
  fin_cases i <;> norm_num [oxCC2, oxB2, oxLo2, oxHi2, oxCq2, QR.toQ]

theorem oxWidth2 (i : Fin 6) : (oxB2.width oxCq2 i).toQ ≤ (oxWq2 i).toQ := by
  fin_cases i <;> norm_num [oxB2, oxLo2, oxHi2, oxCq2, oxWq2, Box.width,
    QR.max, QR.le, QR.sub, QR.toQ]

noncomputable def oxCtx2 : NLCtx oxCert2 where
  D := oxB2.toSet
  c := oxCC2
  wQ := oxWC2
  hc := oxMem2
  hcdef := rfl
  hW := by intro i; rfl
  hconv := by
    intro x hx t ht
    exact oxB2.convex_combo hx oxMem2 t ht
  hw := by
    intro x hx i
    have h1 := oxB2.abs_sub_le_width (c := oxCq2) hx i
    have h2 : ((oxB2.width oxCq2 i).toQ : ℝ) ≤ (oxWC2 i : ℝ) := by
      exact_mod_cast oxWidth2 i
    exact le_trans h1 h2

def oxData2 (root : Jet 6) : AffineData 6 where
  c := oxCq2
  w := oxWq2
  fint := root.v
  gint := root.g
  Hint := root.e

/-- **Slice leaf 2**: `ValidA` for the subtree root, `h_mem` from the S1
checker over the literal hints. -/
theorem oxValid2 : ∃ f, ValidA f oxB2 (oxData2 oxRoot) := by
  obtain ⟨root, rest, hfold⟩ := fold_exists_len oxCert2 oxFoldLen2
  have hpre : ∀ nd ∈ oxNodes, oxPre nd = true :=
    fun nd hnd => List.all_eq_true.mp oxNodesPre nd hnd
  obtain ⟨preS, hpreS, _hmap⟩ :=
    fold_sound (evalStep oxCert2) (stdStep oxCert2 oxCtx2) oxPre
      (fun prev nd X hp h => oxStepAgree oxCert2 oxCtx2 prev nd X hp h)
      oxNodes [] [] hpre rfl (root :: rest) hfold
  have hmapF : oxTrace.map (·.1) = oxNodes :=
    map_fst_zip_len _ _ (by decide)
  have hmapS : oxTrace.map (·.2) = oxHints :=
    map_snd_zip_len _ _ (by decide)
  have hfoldS : Fold (stdStep oxCert2 oxCtx2) (oxTrace.map (·.1)) [] = some preS := by
    rw [hmapF]; exact hpreS
  obtain ⟨preD', hpreD', _hlenD', hen'⟩ :=
    s1check_sound oxCert2 oxCtx2 (stdStep oxCert2 oxCtx2)
      (fun preS preD nd R Z S hen hrule hS hcov =>
        s1step_std oxCert2 oxCtx2 hen hrule hS hcov)
      oxTrace [] [] (by rfl)
      (by intro a A' A h1 _; simp only [idxGetG, nthOptG] at h1; cases h1)
      oxCheck2 preS hfoldS
  have hlenS : preS.length = 93 := by
    have h := Fold_length (stdStep oxCert2 oxCtx2) oxNodes [] preS hpreS
    simp only [List.length_nil] at h
    rw [h]
    decide
  cases preS with
  | nil => simp at hlenS
  | cons A' restS =>
    have hlenR : restS.length = 92 := by
      simp only [List.length_cons] at hlenS; omega
    have hA' : idxGetG (A' :: restS) 92 = some A' := by
      rw [show (92 : Nat) = restS.length from hlenR.symm]
      exact idxGetG_head A' restS
    have hroot : idxGetG preD' 92 = some oxRoot := by
      rw [hpreD', hmapS]
      simp only [List.append_nil]
      rfl
    have henR := hen' 92 A' oxRoot hA' hroot
    exact ⟨A'.f, henR.v_mem, henR.g_mem, henR.e_mem, henR.diff2⟩


def oxB3 : Box 6 := ⟨oxLo3, oxHi3⟩
def oxCC3 : Fin 6 → ℝ := fun i => (oxCq3 i).toQ
def oxWC3 : Fin 6 → ℚ := fun i => (oxWq3 i).toQ

theorem oxMem3 : oxCC3 ∈ oxB3.toSet := by
  intro i
  fin_cases i <;> norm_num [oxCC3, oxB3, oxLo3, oxHi3, oxCq3, QR.toQ]

theorem oxWidth3 (i : Fin 6) : (oxB3.width oxCq3 i).toQ ≤ (oxWq3 i).toQ := by
  fin_cases i <;> norm_num [oxB3, oxLo3, oxHi3, oxCq3, oxWq3, Box.width,
    QR.max, QR.le, QR.sub, QR.toQ]

noncomputable def oxCtx3 : NLCtx oxCert3 where
  D := oxB3.toSet
  c := oxCC3
  wQ := oxWC3
  hc := oxMem3
  hcdef := rfl
  hW := by intro i; rfl
  hconv := by
    intro x hx t ht
    exact oxB3.convex_combo hx oxMem3 t ht
  hw := by
    intro x hx i
    have h1 := oxB3.abs_sub_le_width (c := oxCq3) hx i
    have h2 : ((oxB3.width oxCq3 i).toQ : ℝ) ≤ (oxWC3 i : ℝ) := by
      exact_mod_cast oxWidth3 i
    exact le_trans h1 h2

def oxData3 (root : Jet 6) : AffineData 6 where
  c := oxCq3
  w := oxWq3
  fint := root.v
  gint := root.g
  Hint := root.e

/-- **Slice leaf 3**: `ValidA` for the subtree root, `h_mem` from the S1
checker over the literal hints. -/
theorem oxValid3 : ∃ f, ValidA f oxB3 (oxData3 oxRoot) := by
  obtain ⟨root, rest, hfold⟩ := fold_exists_len oxCert3 oxFoldLen3
  have hpre : ∀ nd ∈ oxNodes, oxPre nd = true :=
    fun nd hnd => List.all_eq_true.mp oxNodesPre nd hnd
  obtain ⟨preS, hpreS, _hmap⟩ :=
    fold_sound (evalStep oxCert3) (stdStep oxCert3 oxCtx3) oxPre
      (fun prev nd X hp h => oxStepAgree oxCert3 oxCtx3 prev nd X hp h)
      oxNodes [] [] hpre rfl (root :: rest) hfold
  have hmapF : oxTrace.map (·.1) = oxNodes :=
    map_fst_zip_len _ _ (by decide)
  have hmapS : oxTrace.map (·.2) = oxHints :=
    map_snd_zip_len _ _ (by decide)
  have hfoldS : Fold (stdStep oxCert3 oxCtx3) (oxTrace.map (·.1)) [] = some preS := by
    rw [hmapF]; exact hpreS
  obtain ⟨preD', hpreD', _hlenD', hen'⟩ :=
    s1check_sound oxCert3 oxCtx3 (stdStep oxCert3 oxCtx3)
      (fun preS preD nd R Z S hen hrule hS hcov =>
        s1step_std oxCert3 oxCtx3 hen hrule hS hcov)
      oxTrace [] [] (by rfl)
      (by intro a A' A h1 _; simp only [idxGetG, nthOptG] at h1; cases h1)
      oxCheck3 preS hfoldS
  have hlenS : preS.length = 93 := by
    have h := Fold_length (stdStep oxCert3 oxCtx3) oxNodes [] preS hpreS
    simp only [List.length_nil] at h
    rw [h]
    decide
  cases preS with
  | nil => simp at hlenS
  | cons A' restS =>
    have hlenR : restS.length = 92 := by
      simp only [List.length_cons] at hlenS; omega
    have hA' : idxGetG (A' :: restS) 92 = some A' := by
      rw [show (92 : Nat) = restS.length from hlenR.symm]
      exact idxGetG_head A' restS
    have hroot : idxGetG preD' 92 = some oxRoot := by
      rw [hpreD', hmapS]
      simp only [List.append_nil]
      rfl
    have henR := hen' 92 A' oxRoot hA' hroot
    exact ⟨A'.f, henR.v_mem, henR.g_mem, henR.e_mem, henR.diff2⟩


#print axioms oxValid0
#print axioms oxValid1
#print axioms oxValid2
#print axioms oxValid3

end OxSliceValid0
end Kepler.Text.TaylorCert
