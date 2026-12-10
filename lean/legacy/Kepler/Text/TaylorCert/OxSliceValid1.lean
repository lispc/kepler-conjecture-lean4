/-
Kepler.Text.TaylorCert.OxSliceValid1 — lane `taylor-cert-oxfamily-ext-w1` (2026-12-02).

**Ox `vol_t` slice: `ValidA` for leaves 4..7.**  Imports the shared DAG,
literal hints, certificates and checker decisions from `OxSlice`; this module
contains only the semantic glue (`stdStep`, `s1check_sound`) and the per-leaf
`ValidA` results.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.OxSlice

namespace Kepler.Text.TaylorCert
namespace OxSliceValid1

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


def oxB4 : Box 6 := ⟨oxLo4, oxHi4⟩
def oxCC4 : Fin 6 → ℝ := fun i => (oxCq4 i).toQ
def oxWC4 : Fin 6 → ℚ := fun i => (oxWq4 i).toQ

theorem oxMem4 : oxCC4 ∈ oxB4.toSet := by
  intro i
  fin_cases i <;> norm_num [oxCC4, oxB4, oxLo4, oxHi4, oxCq4, QR.toQ]

theorem oxWidth4 (i : Fin 6) : (oxB4.width oxCq4 i).toQ ≤ (oxWq4 i).toQ := by
  fin_cases i <;> norm_num [oxB4, oxLo4, oxHi4, oxCq4, oxWq4, Box.width,
    QR.max, QR.le, QR.sub, QR.toQ]

noncomputable def oxCtx4 : NLCtx oxCert4 where
  D := oxB4.toSet
  c := oxCC4
  wQ := oxWC4
  hc := oxMem4
  hcdef := rfl
  hW := by intro i; rfl
  hconv := by
    intro x hx t ht
    exact oxB4.convex_combo hx oxMem4 t ht
  hw := by
    intro x hx i
    have h1 := oxB4.abs_sub_le_width (c := oxCq4) hx i
    have h2 : ((oxB4.width oxCq4 i).toQ : ℝ) ≤ (oxWC4 i : ℝ) := by
      exact_mod_cast oxWidth4 i
    exact le_trans h1 h2

def oxData4 (root : Jet 6) : AffineData 6 where
  c := oxCq4
  w := oxWq4
  fint := root.v
  gint := root.g
  Hint := root.e

/-- **Slice leaf 4**: `ValidA` for the subtree root, `h_mem` from the S1
checker over the literal hints. -/
theorem oxValid4 : ∃ f, ValidA f oxB4 (oxData4 oxRoot) := by
  obtain ⟨root, rest, hfold⟩ := fold_exists_len oxCert4 oxFoldLen4
  have hpre : ∀ nd ∈ oxNodes, oxPre nd = true :=
    fun nd hnd => List.all_eq_true.mp oxNodesPre nd hnd
  obtain ⟨preS, hpreS, _hmap⟩ :=
    fold_sound (evalStep oxCert4) (stdStep oxCert4 oxCtx4) oxPre
      (fun prev nd X hp h => oxStepAgree oxCert4 oxCtx4 prev nd X hp h)
      oxNodes [] [] hpre rfl (root :: rest) hfold
  have hmapF : oxTrace.map (·.1) = oxNodes :=
    map_fst_zip_len _ _ (by decide)
  have hmapS : oxTrace.map (·.2) = oxHints :=
    map_snd_zip_len _ _ (by decide)
  have hfoldS : Fold (stdStep oxCert4 oxCtx4) (oxTrace.map (·.1)) [] = some preS := by
    rw [hmapF]; exact hpreS
  obtain ⟨preD', hpreD', _hlenD', hen'⟩ :=
    s1check_sound oxCert4 oxCtx4 (stdStep oxCert4 oxCtx4)
      (fun preS preD nd R Z S hen hrule hS hcov =>
        s1step_std oxCert4 oxCtx4 hen hrule hS hcov)
      oxTrace [] [] (by rfl)
      (by intro a A' A h1 _; simp only [idxGetG, nthOptG] at h1; cases h1)
      oxCheck4 preS hfoldS
  have hlenS : preS.length = 93 := by
    have h := Fold_length (stdStep oxCert4 oxCtx4) oxNodes [] preS hpreS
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


def oxB5 : Box 6 := ⟨oxLo5, oxHi5⟩
def oxCC5 : Fin 6 → ℝ := fun i => (oxCq5 i).toQ
def oxWC5 : Fin 6 → ℚ := fun i => (oxWq5 i).toQ

theorem oxMem5 : oxCC5 ∈ oxB5.toSet := by
  intro i
  fin_cases i <;> norm_num [oxCC5, oxB5, oxLo5, oxHi5, oxCq5, QR.toQ]

theorem oxWidth5 (i : Fin 6) : (oxB5.width oxCq5 i).toQ ≤ (oxWq5 i).toQ := by
  fin_cases i <;> norm_num [oxB5, oxLo5, oxHi5, oxCq5, oxWq5, Box.width,
    QR.max, QR.le, QR.sub, QR.toQ]

noncomputable def oxCtx5 : NLCtx oxCert5 where
  D := oxB5.toSet
  c := oxCC5
  wQ := oxWC5
  hc := oxMem5
  hcdef := rfl
  hW := by intro i; rfl
  hconv := by
    intro x hx t ht
    exact oxB5.convex_combo hx oxMem5 t ht
  hw := by
    intro x hx i
    have h1 := oxB5.abs_sub_le_width (c := oxCq5) hx i
    have h2 : ((oxB5.width oxCq5 i).toQ : ℝ) ≤ (oxWC5 i : ℝ) := by
      exact_mod_cast oxWidth5 i
    exact le_trans h1 h2

def oxData5 (root : Jet 6) : AffineData 6 where
  c := oxCq5
  w := oxWq5
  fint := root.v
  gint := root.g
  Hint := root.e

/-- **Slice leaf 5**: `ValidA` for the subtree root, `h_mem` from the S1
checker over the literal hints. -/
theorem oxValid5 : ∃ f, ValidA f oxB5 (oxData5 oxRoot) := by
  obtain ⟨root, rest, hfold⟩ := fold_exists_len oxCert5 oxFoldLen5
  have hpre : ∀ nd ∈ oxNodes, oxPre nd = true :=
    fun nd hnd => List.all_eq_true.mp oxNodesPre nd hnd
  obtain ⟨preS, hpreS, _hmap⟩ :=
    fold_sound (evalStep oxCert5) (stdStep oxCert5 oxCtx5) oxPre
      (fun prev nd X hp h => oxStepAgree oxCert5 oxCtx5 prev nd X hp h)
      oxNodes [] [] hpre rfl (root :: rest) hfold
  have hmapF : oxTrace.map (·.1) = oxNodes :=
    map_fst_zip_len _ _ (by decide)
  have hmapS : oxTrace.map (·.2) = oxHints :=
    map_snd_zip_len _ _ (by decide)
  have hfoldS : Fold (stdStep oxCert5 oxCtx5) (oxTrace.map (·.1)) [] = some preS := by
    rw [hmapF]; exact hpreS
  obtain ⟨preD', hpreD', _hlenD', hen'⟩ :=
    s1check_sound oxCert5 oxCtx5 (stdStep oxCert5 oxCtx5)
      (fun preS preD nd R Z S hen hrule hS hcov =>
        s1step_std oxCert5 oxCtx5 hen hrule hS hcov)
      oxTrace [] [] (by rfl)
      (by intro a A' A h1 _; simp only [idxGetG, nthOptG] at h1; cases h1)
      oxCheck5 preS hfoldS
  have hlenS : preS.length = 93 := by
    have h := Fold_length (stdStep oxCert5 oxCtx5) oxNodes [] preS hpreS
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


def oxB6 : Box 6 := ⟨oxLo6, oxHi6⟩
def oxCC6 : Fin 6 → ℝ := fun i => (oxCq6 i).toQ
def oxWC6 : Fin 6 → ℚ := fun i => (oxWq6 i).toQ

theorem oxMem6 : oxCC6 ∈ oxB6.toSet := by
  intro i
  fin_cases i <;> norm_num [oxCC6, oxB6, oxLo6, oxHi6, oxCq6, QR.toQ]

theorem oxWidth6 (i : Fin 6) : (oxB6.width oxCq6 i).toQ ≤ (oxWq6 i).toQ := by
  fin_cases i <;> norm_num [oxB6, oxLo6, oxHi6, oxCq6, oxWq6, Box.width,
    QR.max, QR.le, QR.sub, QR.toQ]

noncomputable def oxCtx6 : NLCtx oxCert6 where
  D := oxB6.toSet
  c := oxCC6
  wQ := oxWC6
  hc := oxMem6
  hcdef := rfl
  hW := by intro i; rfl
  hconv := by
    intro x hx t ht
    exact oxB6.convex_combo hx oxMem6 t ht
  hw := by
    intro x hx i
    have h1 := oxB6.abs_sub_le_width (c := oxCq6) hx i
    have h2 : ((oxB6.width oxCq6 i).toQ : ℝ) ≤ (oxWC6 i : ℝ) := by
      exact_mod_cast oxWidth6 i
    exact le_trans h1 h2

def oxData6 (root : Jet 6) : AffineData 6 where
  c := oxCq6
  w := oxWq6
  fint := root.v
  gint := root.g
  Hint := root.e

/-- **Slice leaf 6**: `ValidA` for the subtree root, `h_mem` from the S1
checker over the literal hints. -/
theorem oxValid6 : ∃ f, ValidA f oxB6 (oxData6 oxRoot) := by
  obtain ⟨root, rest, hfold⟩ := fold_exists_len oxCert6 oxFoldLen6
  have hpre : ∀ nd ∈ oxNodes, oxPre nd = true :=
    fun nd hnd => List.all_eq_true.mp oxNodesPre nd hnd
  obtain ⟨preS, hpreS, _hmap⟩ :=
    fold_sound (evalStep oxCert6) (stdStep oxCert6 oxCtx6) oxPre
      (fun prev nd X hp h => oxStepAgree oxCert6 oxCtx6 prev nd X hp h)
      oxNodes [] [] hpre rfl (root :: rest) hfold
  have hmapF : oxTrace.map (·.1) = oxNodes :=
    map_fst_zip_len _ _ (by decide)
  have hmapS : oxTrace.map (·.2) = oxHints :=
    map_snd_zip_len _ _ (by decide)
  have hfoldS : Fold (stdStep oxCert6 oxCtx6) (oxTrace.map (·.1)) [] = some preS := by
    rw [hmapF]; exact hpreS
  obtain ⟨preD', hpreD', _hlenD', hen'⟩ :=
    s1check_sound oxCert6 oxCtx6 (stdStep oxCert6 oxCtx6)
      (fun preS preD nd R Z S hen hrule hS hcov =>
        s1step_std oxCert6 oxCtx6 hen hrule hS hcov)
      oxTrace [] [] (by rfl)
      (by intro a A' A h1 _; simp only [idxGetG, nthOptG] at h1; cases h1)
      oxCheck6 preS hfoldS
  have hlenS : preS.length = 93 := by
    have h := Fold_length (stdStep oxCert6 oxCtx6) oxNodes [] preS hpreS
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


def oxB7 : Box 6 := ⟨oxLo7, oxHi7⟩
def oxCC7 : Fin 6 → ℝ := fun i => (oxCq7 i).toQ
def oxWC7 : Fin 6 → ℚ := fun i => (oxWq7 i).toQ

theorem oxMem7 : oxCC7 ∈ oxB7.toSet := by
  intro i
  fin_cases i <;> norm_num [oxCC7, oxB7, oxLo7, oxHi7, oxCq7, QR.toQ]

theorem oxWidth7 (i : Fin 6) : (oxB7.width oxCq7 i).toQ ≤ (oxWq7 i).toQ := by
  fin_cases i <;> norm_num [oxB7, oxLo7, oxHi7, oxCq7, oxWq7, Box.width,
    QR.max, QR.le, QR.sub, QR.toQ]

noncomputable def oxCtx7 : NLCtx oxCert7 where
  D := oxB7.toSet
  c := oxCC7
  wQ := oxWC7
  hc := oxMem7
  hcdef := rfl
  hW := by intro i; rfl
  hconv := by
    intro x hx t ht
    exact oxB7.convex_combo hx oxMem7 t ht
  hw := by
    intro x hx i
    have h1 := oxB7.abs_sub_le_width (c := oxCq7) hx i
    have h2 : ((oxB7.width oxCq7 i).toQ : ℝ) ≤ (oxWC7 i : ℝ) := by
      exact_mod_cast oxWidth7 i
    exact le_trans h1 h2

def oxData7 (root : Jet 6) : AffineData 6 where
  c := oxCq7
  w := oxWq7
  fint := root.v
  gint := root.g
  Hint := root.e

/-- **Slice leaf 7**: `ValidA` for the subtree root, `h_mem` from the S1
checker over the literal hints. -/
theorem oxValid7 : ∃ f, ValidA f oxB7 (oxData7 oxRoot) := by
  obtain ⟨root, rest, hfold⟩ := fold_exists_len oxCert7 oxFoldLen7
  have hpre : ∀ nd ∈ oxNodes, oxPre nd = true :=
    fun nd hnd => List.all_eq_true.mp oxNodesPre nd hnd
  obtain ⟨preS, hpreS, _hmap⟩ :=
    fold_sound (evalStep oxCert7) (stdStep oxCert7 oxCtx7) oxPre
      (fun prev nd X hp h => oxStepAgree oxCert7 oxCtx7 prev nd X hp h)
      oxNodes [] [] hpre rfl (root :: rest) hfold
  have hmapF : oxTrace.map (·.1) = oxNodes :=
    map_fst_zip_len _ _ (by decide)
  have hmapS : oxTrace.map (·.2) = oxHints :=
    map_snd_zip_len _ _ (by decide)
  have hfoldS : Fold (stdStep oxCert7 oxCtx7) (oxTrace.map (·.1)) [] = some preS := by
    rw [hmapF]; exact hpreS
  obtain ⟨preD', hpreD', _hlenD', hen'⟩ :=
    s1check_sound oxCert7 oxCtx7 (stdStep oxCert7 oxCtx7)
      (fun preS preD nd R Z S hen hrule hS hcov =>
        s1step_std oxCert7 oxCtx7 hen hrule hS hcov)
      oxTrace [] [] (by rfl)
      (by intro a A' A h1 _; simp only [idxGetG, nthOptG] at h1; cases h1)
      oxCheck7 preS hfoldS
  have hlenS : preS.length = 93 := by
    have h := Fold_length (stdStep oxCert7 oxCtx7) oxNodes [] preS hpreS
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


#print axioms oxValid4
#print axioms oxValid5
#print axioms oxValid6
#print axioms oxValid7

end OxSliceValid1
end Kepler.Text.TaylorCert
