/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_072 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

rad2 cover leaves (bank form) over the shared 92-node DAG: each leaf's packed
terminal `pCheckTerm W Cert 0 = true` (one kernel decision) and its `yOfX rad2X > 2`
bank theorem on the leaf box.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.QitnpeaRad2Common

namespace Kepler.Text.QitnpeaRad2Fleet

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorCert.QitnpeaTerm
open Kepler.Text.QitnpeaRad2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-! ## L1152 -/

def L1152Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1152Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1152Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1152Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1152Cert : NLICert6 := mkRad2Cert L1152Lo L1152Hi L1152Cq L1152Wq

def L1152W : Fin 6 → PInt := rad2W L1152Cert

theorem L1152W_le : ∀ i, (L1152Cert.wq i).toQ ≤ (L1152W i).toQ := rad2W_le _

theorem L1152W_nonneg : ∀ i, 0 ≤ (L1152Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1152Wq i).toQ := by fin_cases i <;> norm_num [L1152Wq, QR.toQ]
  exact h

theorem L1152Shape : L1152Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1152Hlo : ∀ i, ((L1152Lo i).toQ : ℝ) ≤ ((L1152Cq i).toQ : ℝ) := by
  intro i
  have h : (L1152Lo i).toQ ≤ (L1152Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1152Hhi : ∀ i, ((L1152Cq i).toQ : ℝ) ≤ ((L1152Hi i).toQ : ℝ) := by
  intro i
  have h : (L1152Cq i).toQ ≤ (L1152Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1152Hwlo : ∀ i, ((L1152Cq i).toQ : ℝ) - ((L1152Lo i).toQ : ℝ) ≤ ((L1152Wq i).toQ : ℝ) := by
  intro i
  have h : (L1152Cq i).toQ - (L1152Lo i).toQ ≤ (L1152Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1152Hwhi : ∀ i, ((L1152Hi i).toQ : ℝ) - ((L1152Cq i).toQ : ℝ) ≤ ((L1152Wq i).toQ : ℝ) := by
  intro i
  have h : (L1152Hi i).toQ - (L1152Cq i).toQ ≤ (L1152Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1152Ctx : NLCtx L1152Cert :=
  mkCtx L1152Cert L1152Hlo L1152Hhi L1152Hwlo L1152Hwhi

/-- **The packed terminal accepts `L1152`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1152Term : pCheckTerm L1152W L1152Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1152TermPos : ∀ x ∈ L1152Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1152Ctx) L1152W_le L1152W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1152Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1152Shape pshapes_len)
    L1152Shape hpos hfoldPS L1152Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1152Bank {x : Fin 6 → ℝ} (hx : x ∈ L1152Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1152TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1153 -/

def L1153Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1153Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1153Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1153Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1153Cert : NLICert6 := mkRad2Cert L1153Lo L1153Hi L1153Cq L1153Wq

def L1153W : Fin 6 → PInt := rad2W L1153Cert

theorem L1153W_le : ∀ i, (L1153Cert.wq i).toQ ≤ (L1153W i).toQ := rad2W_le _

theorem L1153W_nonneg : ∀ i, 0 ≤ (L1153Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1153Wq i).toQ := by fin_cases i <;> norm_num [L1153Wq, QR.toQ]
  exact h

theorem L1153Shape : L1153Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1153Hlo : ∀ i, ((L1153Lo i).toQ : ℝ) ≤ ((L1153Cq i).toQ : ℝ) := by
  intro i
  have h : (L1153Lo i).toQ ≤ (L1153Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1153Hhi : ∀ i, ((L1153Cq i).toQ : ℝ) ≤ ((L1153Hi i).toQ : ℝ) := by
  intro i
  have h : (L1153Cq i).toQ ≤ (L1153Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1153Hwlo : ∀ i, ((L1153Cq i).toQ : ℝ) - ((L1153Lo i).toQ : ℝ) ≤ ((L1153Wq i).toQ : ℝ) := by
  intro i
  have h : (L1153Cq i).toQ - (L1153Lo i).toQ ≤ (L1153Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1153Hwhi : ∀ i, ((L1153Hi i).toQ : ℝ) - ((L1153Cq i).toQ : ℝ) ≤ ((L1153Wq i).toQ : ℝ) := by
  intro i
  have h : (L1153Hi i).toQ - (L1153Cq i).toQ ≤ (L1153Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1153Ctx : NLCtx L1153Cert :=
  mkCtx L1153Cert L1153Hlo L1153Hhi L1153Hwlo L1153Hwhi

/-- **The packed terminal accepts `L1153`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1153Term : pCheckTerm L1153W L1153Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1153TermPos : ∀ x ∈ L1153Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1153Ctx) L1153W_le L1153W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1153Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1153Shape pshapes_len)
    L1153Shape hpos hfoldPS L1153Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1153Bank {x : Fin 6 → ℝ} (hx : x ∈ L1153Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1153TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1154 -/

def L1154Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1154Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1154Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1154Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1154Cert : NLICert6 := mkRad2Cert L1154Lo L1154Hi L1154Cq L1154Wq

def L1154W : Fin 6 → PInt := rad2W L1154Cert

theorem L1154W_le : ∀ i, (L1154Cert.wq i).toQ ≤ (L1154W i).toQ := rad2W_le _

theorem L1154W_nonneg : ∀ i, 0 ≤ (L1154Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1154Wq i).toQ := by fin_cases i <;> norm_num [L1154Wq, QR.toQ]
  exact h

theorem L1154Shape : L1154Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1154Hlo : ∀ i, ((L1154Lo i).toQ : ℝ) ≤ ((L1154Cq i).toQ : ℝ) := by
  intro i
  have h : (L1154Lo i).toQ ≤ (L1154Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1154Hhi : ∀ i, ((L1154Cq i).toQ : ℝ) ≤ ((L1154Hi i).toQ : ℝ) := by
  intro i
  have h : (L1154Cq i).toQ ≤ (L1154Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1154Hwlo : ∀ i, ((L1154Cq i).toQ : ℝ) - ((L1154Lo i).toQ : ℝ) ≤ ((L1154Wq i).toQ : ℝ) := by
  intro i
  have h : (L1154Cq i).toQ - (L1154Lo i).toQ ≤ (L1154Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1154Hwhi : ∀ i, ((L1154Hi i).toQ : ℝ) - ((L1154Cq i).toQ : ℝ) ≤ ((L1154Wq i).toQ : ℝ) := by
  intro i
  have h : (L1154Hi i).toQ - (L1154Cq i).toQ ≤ (L1154Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1154Ctx : NLCtx L1154Cert :=
  mkCtx L1154Cert L1154Hlo L1154Hhi L1154Hwlo L1154Hwhi

/-- **The packed terminal accepts `L1154`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1154Term : pCheckTerm L1154W L1154Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1154TermPos : ∀ x ∈ L1154Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1154Ctx) L1154W_le L1154W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1154Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1154Shape pshapes_len)
    L1154Shape hpos hfoldPS L1154Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1154Bank {x : Fin 6 → ℝ} (hx : x ∈ L1154Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1154TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1155 -/

def L1155Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1155Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1155Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1155Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1155Cert : NLICert6 := mkRad2Cert L1155Lo L1155Hi L1155Cq L1155Wq

def L1155W : Fin 6 → PInt := rad2W L1155Cert

theorem L1155W_le : ∀ i, (L1155Cert.wq i).toQ ≤ (L1155W i).toQ := rad2W_le _

theorem L1155W_nonneg : ∀ i, 0 ≤ (L1155Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1155Wq i).toQ := by fin_cases i <;> norm_num [L1155Wq, QR.toQ]
  exact h

theorem L1155Shape : L1155Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1155Hlo : ∀ i, ((L1155Lo i).toQ : ℝ) ≤ ((L1155Cq i).toQ : ℝ) := by
  intro i
  have h : (L1155Lo i).toQ ≤ (L1155Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1155Hhi : ∀ i, ((L1155Cq i).toQ : ℝ) ≤ ((L1155Hi i).toQ : ℝ) := by
  intro i
  have h : (L1155Cq i).toQ ≤ (L1155Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1155Hwlo : ∀ i, ((L1155Cq i).toQ : ℝ) - ((L1155Lo i).toQ : ℝ) ≤ ((L1155Wq i).toQ : ℝ) := by
  intro i
  have h : (L1155Cq i).toQ - (L1155Lo i).toQ ≤ (L1155Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1155Hwhi : ∀ i, ((L1155Hi i).toQ : ℝ) - ((L1155Cq i).toQ : ℝ) ≤ ((L1155Wq i).toQ : ℝ) := by
  intro i
  have h : (L1155Hi i).toQ - (L1155Cq i).toQ ≤ (L1155Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1155Ctx : NLCtx L1155Cert :=
  mkCtx L1155Cert L1155Hlo L1155Hhi L1155Hwlo L1155Hwhi

/-- **The packed terminal accepts `L1155`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1155Term : pCheckTerm L1155W L1155Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1155TermPos : ∀ x ∈ L1155Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1155Ctx) L1155W_le L1155W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1155Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1155Shape pshapes_len)
    L1155Shape hpos hfoldPS L1155Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1155Bank {x : Fin 6 → ℝ} (hx : x ∈ L1155Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1155TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1156 -/

def L1156Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1156Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1156Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1156Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1156Cert : NLICert6 := mkRad2Cert L1156Lo L1156Hi L1156Cq L1156Wq

def L1156W : Fin 6 → PInt := rad2W L1156Cert

theorem L1156W_le : ∀ i, (L1156Cert.wq i).toQ ≤ (L1156W i).toQ := rad2W_le _

theorem L1156W_nonneg : ∀ i, 0 ≤ (L1156Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1156Wq i).toQ := by fin_cases i <;> norm_num [L1156Wq, QR.toQ]
  exact h

theorem L1156Shape : L1156Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1156Hlo : ∀ i, ((L1156Lo i).toQ : ℝ) ≤ ((L1156Cq i).toQ : ℝ) := by
  intro i
  have h : (L1156Lo i).toQ ≤ (L1156Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1156Hhi : ∀ i, ((L1156Cq i).toQ : ℝ) ≤ ((L1156Hi i).toQ : ℝ) := by
  intro i
  have h : (L1156Cq i).toQ ≤ (L1156Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1156Hwlo : ∀ i, ((L1156Cq i).toQ : ℝ) - ((L1156Lo i).toQ : ℝ) ≤ ((L1156Wq i).toQ : ℝ) := by
  intro i
  have h : (L1156Cq i).toQ - (L1156Lo i).toQ ≤ (L1156Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1156Hwhi : ∀ i, ((L1156Hi i).toQ : ℝ) - ((L1156Cq i).toQ : ℝ) ≤ ((L1156Wq i).toQ : ℝ) := by
  intro i
  have h : (L1156Hi i).toQ - (L1156Cq i).toQ ≤ (L1156Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1156Ctx : NLCtx L1156Cert :=
  mkCtx L1156Cert L1156Hlo L1156Hhi L1156Hwlo L1156Hwhi

/-- **The packed terminal accepts `L1156`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1156Term : pCheckTerm L1156W L1156Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1156TermPos : ∀ x ∈ L1156Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1156Ctx) L1156W_le L1156W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1156Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1156Shape pshapes_len)
    L1156Shape hpos hfoldPS L1156Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1156Bank {x : Fin 6 → ℝ} (hx : x ∈ L1156Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1156TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1157 -/

def L1157Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1157Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1157Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1157Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1157Cert : NLICert6 := mkRad2Cert L1157Lo L1157Hi L1157Cq L1157Wq

def L1157W : Fin 6 → PInt := rad2W L1157Cert

theorem L1157W_le : ∀ i, (L1157Cert.wq i).toQ ≤ (L1157W i).toQ := rad2W_le _

theorem L1157W_nonneg : ∀ i, 0 ≤ (L1157Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1157Wq i).toQ := by fin_cases i <;> norm_num [L1157Wq, QR.toQ]
  exact h

theorem L1157Shape : L1157Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1157Hlo : ∀ i, ((L1157Lo i).toQ : ℝ) ≤ ((L1157Cq i).toQ : ℝ) := by
  intro i
  have h : (L1157Lo i).toQ ≤ (L1157Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1157Hhi : ∀ i, ((L1157Cq i).toQ : ℝ) ≤ ((L1157Hi i).toQ : ℝ) := by
  intro i
  have h : (L1157Cq i).toQ ≤ (L1157Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1157Hwlo : ∀ i, ((L1157Cq i).toQ : ℝ) - ((L1157Lo i).toQ : ℝ) ≤ ((L1157Wq i).toQ : ℝ) := by
  intro i
  have h : (L1157Cq i).toQ - (L1157Lo i).toQ ≤ (L1157Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1157Hwhi : ∀ i, ((L1157Hi i).toQ : ℝ) - ((L1157Cq i).toQ : ℝ) ≤ ((L1157Wq i).toQ : ℝ) := by
  intro i
  have h : (L1157Hi i).toQ - (L1157Cq i).toQ ≤ (L1157Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1157Ctx : NLCtx L1157Cert :=
  mkCtx L1157Cert L1157Hlo L1157Hhi L1157Hwlo L1157Hwhi

/-- **The packed terminal accepts `L1157`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1157Term : pCheckTerm L1157W L1157Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1157TermPos : ∀ x ∈ L1157Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1157Ctx) L1157W_le L1157W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1157Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1157Shape pshapes_len)
    L1157Shape hpos hfoldPS L1157Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1157Bank {x : Fin 6 → ℝ} (hx : x ∈ L1157Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1157TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1158 -/

def L1158Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1158Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1158Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1158Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1158Cert : NLICert6 := mkRad2Cert L1158Lo L1158Hi L1158Cq L1158Wq

def L1158W : Fin 6 → PInt := rad2W L1158Cert

theorem L1158W_le : ∀ i, (L1158Cert.wq i).toQ ≤ (L1158W i).toQ := rad2W_le _

theorem L1158W_nonneg : ∀ i, 0 ≤ (L1158Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1158Wq i).toQ := by fin_cases i <;> norm_num [L1158Wq, QR.toQ]
  exact h

theorem L1158Shape : L1158Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1158Hlo : ∀ i, ((L1158Lo i).toQ : ℝ) ≤ ((L1158Cq i).toQ : ℝ) := by
  intro i
  have h : (L1158Lo i).toQ ≤ (L1158Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1158Hhi : ∀ i, ((L1158Cq i).toQ : ℝ) ≤ ((L1158Hi i).toQ : ℝ) := by
  intro i
  have h : (L1158Cq i).toQ ≤ (L1158Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1158Hwlo : ∀ i, ((L1158Cq i).toQ : ℝ) - ((L1158Lo i).toQ : ℝ) ≤ ((L1158Wq i).toQ : ℝ) := by
  intro i
  have h : (L1158Cq i).toQ - (L1158Lo i).toQ ≤ (L1158Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1158Hwhi : ∀ i, ((L1158Hi i).toQ : ℝ) - ((L1158Cq i).toQ : ℝ) ≤ ((L1158Wq i).toQ : ℝ) := by
  intro i
  have h : (L1158Hi i).toQ - (L1158Cq i).toQ ≤ (L1158Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1158Ctx : NLCtx L1158Cert :=
  mkCtx L1158Cert L1158Hlo L1158Hhi L1158Hwlo L1158Hwhi

/-- **The packed terminal accepts `L1158`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1158Term : pCheckTerm L1158W L1158Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1158TermPos : ∀ x ∈ L1158Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1158Ctx) L1158W_le L1158W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1158Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1158Shape pshapes_len)
    L1158Shape hpos hfoldPS L1158Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1158Bank {x : Fin 6 → ℝ} (hx : x ∈ L1158Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1158TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1159 -/

def L1159Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1159Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1159Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1159Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1159Cert : NLICert6 := mkRad2Cert L1159Lo L1159Hi L1159Cq L1159Wq

def L1159W : Fin 6 → PInt := rad2W L1159Cert

theorem L1159W_le : ∀ i, (L1159Cert.wq i).toQ ≤ (L1159W i).toQ := rad2W_le _

theorem L1159W_nonneg : ∀ i, 0 ≤ (L1159Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1159Wq i).toQ := by fin_cases i <;> norm_num [L1159Wq, QR.toQ]
  exact h

theorem L1159Shape : L1159Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1159Hlo : ∀ i, ((L1159Lo i).toQ : ℝ) ≤ ((L1159Cq i).toQ : ℝ) := by
  intro i
  have h : (L1159Lo i).toQ ≤ (L1159Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1159Hhi : ∀ i, ((L1159Cq i).toQ : ℝ) ≤ ((L1159Hi i).toQ : ℝ) := by
  intro i
  have h : (L1159Cq i).toQ ≤ (L1159Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1159Hwlo : ∀ i, ((L1159Cq i).toQ : ℝ) - ((L1159Lo i).toQ : ℝ) ≤ ((L1159Wq i).toQ : ℝ) := by
  intro i
  have h : (L1159Cq i).toQ - (L1159Lo i).toQ ≤ (L1159Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1159Hwhi : ∀ i, ((L1159Hi i).toQ : ℝ) - ((L1159Cq i).toQ : ℝ) ≤ ((L1159Wq i).toQ : ℝ) := by
  intro i
  have h : (L1159Hi i).toQ - (L1159Cq i).toQ ≤ (L1159Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1159Ctx : NLCtx L1159Cert :=
  mkCtx L1159Cert L1159Hlo L1159Hhi L1159Hwlo L1159Hwhi

/-- **The packed terminal accepts `L1159`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1159Term : pCheckTerm L1159W L1159Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1159TermPos : ∀ x ∈ L1159Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1159Ctx) L1159W_le L1159W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1159Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1159Shape pshapes_len)
    L1159Shape hpos hfoldPS L1159Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1159Bank {x : Fin 6 → ℝ} (hx : x ∈ L1159Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1159TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1160 -/

def L1160Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1160Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1160Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1160Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1160Cert : NLICert6 := mkRad2Cert L1160Lo L1160Hi L1160Cq L1160Wq

def L1160W : Fin 6 → PInt := rad2W L1160Cert

theorem L1160W_le : ∀ i, (L1160Cert.wq i).toQ ≤ (L1160W i).toQ := rad2W_le _

theorem L1160W_nonneg : ∀ i, 0 ≤ (L1160Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1160Wq i).toQ := by fin_cases i <;> norm_num [L1160Wq, QR.toQ]
  exact h

theorem L1160Shape : L1160Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1160Hlo : ∀ i, ((L1160Lo i).toQ : ℝ) ≤ ((L1160Cq i).toQ : ℝ) := by
  intro i
  have h : (L1160Lo i).toQ ≤ (L1160Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1160Hhi : ∀ i, ((L1160Cq i).toQ : ℝ) ≤ ((L1160Hi i).toQ : ℝ) := by
  intro i
  have h : (L1160Cq i).toQ ≤ (L1160Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1160Hwlo : ∀ i, ((L1160Cq i).toQ : ℝ) - ((L1160Lo i).toQ : ℝ) ≤ ((L1160Wq i).toQ : ℝ) := by
  intro i
  have h : (L1160Cq i).toQ - (L1160Lo i).toQ ≤ (L1160Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1160Hwhi : ∀ i, ((L1160Hi i).toQ : ℝ) - ((L1160Cq i).toQ : ℝ) ≤ ((L1160Wq i).toQ : ℝ) := by
  intro i
  have h : (L1160Hi i).toQ - (L1160Cq i).toQ ≤ (L1160Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1160Ctx : NLCtx L1160Cert :=
  mkCtx L1160Cert L1160Hlo L1160Hhi L1160Hwlo L1160Hwhi

/-- **The packed terminal accepts `L1160`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1160Term : pCheckTerm L1160W L1160Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1160TermPos : ∀ x ∈ L1160Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1160Ctx) L1160W_le L1160W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1160Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1160Shape pshapes_len)
    L1160Shape hpos hfoldPS L1160Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1160Bank {x : Fin 6 → ℝ} (hx : x ∈ L1160Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1160TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1161 -/

def L1161Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1161Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1161Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1161Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1161Cert : NLICert6 := mkRad2Cert L1161Lo L1161Hi L1161Cq L1161Wq

def L1161W : Fin 6 → PInt := rad2W L1161Cert

theorem L1161W_le : ∀ i, (L1161Cert.wq i).toQ ≤ (L1161W i).toQ := rad2W_le _

theorem L1161W_nonneg : ∀ i, 0 ≤ (L1161Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1161Wq i).toQ := by fin_cases i <;> norm_num [L1161Wq, QR.toQ]
  exact h

theorem L1161Shape : L1161Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1161Hlo : ∀ i, ((L1161Lo i).toQ : ℝ) ≤ ((L1161Cq i).toQ : ℝ) := by
  intro i
  have h : (L1161Lo i).toQ ≤ (L1161Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1161Hhi : ∀ i, ((L1161Cq i).toQ : ℝ) ≤ ((L1161Hi i).toQ : ℝ) := by
  intro i
  have h : (L1161Cq i).toQ ≤ (L1161Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1161Hwlo : ∀ i, ((L1161Cq i).toQ : ℝ) - ((L1161Lo i).toQ : ℝ) ≤ ((L1161Wq i).toQ : ℝ) := by
  intro i
  have h : (L1161Cq i).toQ - (L1161Lo i).toQ ≤ (L1161Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1161Hwhi : ∀ i, ((L1161Hi i).toQ : ℝ) - ((L1161Cq i).toQ : ℝ) ≤ ((L1161Wq i).toQ : ℝ) := by
  intro i
  have h : (L1161Hi i).toQ - (L1161Cq i).toQ ≤ (L1161Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1161Ctx : NLCtx L1161Cert :=
  mkCtx L1161Cert L1161Hlo L1161Hhi L1161Hwlo L1161Hwhi

/-- **The packed terminal accepts `L1161`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1161Term : pCheckTerm L1161W L1161Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1161TermPos : ∀ x ∈ L1161Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1161Ctx) L1161W_le L1161W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1161Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1161Shape pshapes_len)
    L1161Shape hpos hfoldPS L1161Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1161Bank {x : Fin 6 → ℝ} (hx : x ∈ L1161Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1161TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1162 -/

def L1162Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1162Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1162Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1162Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1162Cert : NLICert6 := mkRad2Cert L1162Lo L1162Hi L1162Cq L1162Wq

def L1162W : Fin 6 → PInt := rad2W L1162Cert

theorem L1162W_le : ∀ i, (L1162Cert.wq i).toQ ≤ (L1162W i).toQ := rad2W_le _

theorem L1162W_nonneg : ∀ i, 0 ≤ (L1162Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1162Wq i).toQ := by fin_cases i <;> norm_num [L1162Wq, QR.toQ]
  exact h

theorem L1162Shape : L1162Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1162Hlo : ∀ i, ((L1162Lo i).toQ : ℝ) ≤ ((L1162Cq i).toQ : ℝ) := by
  intro i
  have h : (L1162Lo i).toQ ≤ (L1162Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1162Hhi : ∀ i, ((L1162Cq i).toQ : ℝ) ≤ ((L1162Hi i).toQ : ℝ) := by
  intro i
  have h : (L1162Cq i).toQ ≤ (L1162Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1162Hwlo : ∀ i, ((L1162Cq i).toQ : ℝ) - ((L1162Lo i).toQ : ℝ) ≤ ((L1162Wq i).toQ : ℝ) := by
  intro i
  have h : (L1162Cq i).toQ - (L1162Lo i).toQ ≤ (L1162Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1162Hwhi : ∀ i, ((L1162Hi i).toQ : ℝ) - ((L1162Cq i).toQ : ℝ) ≤ ((L1162Wq i).toQ : ℝ) := by
  intro i
  have h : (L1162Hi i).toQ - (L1162Cq i).toQ ≤ (L1162Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1162Ctx : NLCtx L1162Cert :=
  mkCtx L1162Cert L1162Hlo L1162Hhi L1162Hwlo L1162Hwhi

/-- **The packed terminal accepts `L1162`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1162Term : pCheckTerm L1162W L1162Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1162TermPos : ∀ x ∈ L1162Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1162Ctx) L1162W_le L1162W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1162Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1162Shape pshapes_len)
    L1162Shape hpos hfoldPS L1162Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1162Bank {x : Fin 6 → ℝ} (hx : x ∈ L1162Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1162TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1163 -/

def L1163Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1163Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1163Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1163Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1163Cert : NLICert6 := mkRad2Cert L1163Lo L1163Hi L1163Cq L1163Wq

def L1163W : Fin 6 → PInt := rad2W L1163Cert

theorem L1163W_le : ∀ i, (L1163Cert.wq i).toQ ≤ (L1163W i).toQ := rad2W_le _

theorem L1163W_nonneg : ∀ i, 0 ≤ (L1163Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1163Wq i).toQ := by fin_cases i <;> norm_num [L1163Wq, QR.toQ]
  exact h

theorem L1163Shape : L1163Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1163Hlo : ∀ i, ((L1163Lo i).toQ : ℝ) ≤ ((L1163Cq i).toQ : ℝ) := by
  intro i
  have h : (L1163Lo i).toQ ≤ (L1163Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1163Hhi : ∀ i, ((L1163Cq i).toQ : ℝ) ≤ ((L1163Hi i).toQ : ℝ) := by
  intro i
  have h : (L1163Cq i).toQ ≤ (L1163Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1163Hwlo : ∀ i, ((L1163Cq i).toQ : ℝ) - ((L1163Lo i).toQ : ℝ) ≤ ((L1163Wq i).toQ : ℝ) := by
  intro i
  have h : (L1163Cq i).toQ - (L1163Lo i).toQ ≤ (L1163Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1163Hwhi : ∀ i, ((L1163Hi i).toQ : ℝ) - ((L1163Cq i).toQ : ℝ) ≤ ((L1163Wq i).toQ : ℝ) := by
  intro i
  have h : (L1163Hi i).toQ - (L1163Cq i).toQ ≤ (L1163Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1163Ctx : NLCtx L1163Cert :=
  mkCtx L1163Cert L1163Hlo L1163Hhi L1163Hwlo L1163Hwhi

/-- **The packed terminal accepts `L1163`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1163Term : pCheckTerm L1163W L1163Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1163TermPos : ∀ x ∈ L1163Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1163Ctx) L1163W_le L1163W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1163Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1163Shape pshapes_len)
    L1163Shape hpos hfoldPS L1163Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1163Bank {x : Fin 6 → ℝ} (hx : x ∈ L1163Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1163TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1164 -/

def L1164Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1164Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1164Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1164Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1164Cert : NLICert6 := mkRad2Cert L1164Lo L1164Hi L1164Cq L1164Wq

def L1164W : Fin 6 → PInt := rad2W L1164Cert

theorem L1164W_le : ∀ i, (L1164Cert.wq i).toQ ≤ (L1164W i).toQ := rad2W_le _

theorem L1164W_nonneg : ∀ i, 0 ≤ (L1164Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1164Wq i).toQ := by fin_cases i <;> norm_num [L1164Wq, QR.toQ]
  exact h

theorem L1164Shape : L1164Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1164Hlo : ∀ i, ((L1164Lo i).toQ : ℝ) ≤ ((L1164Cq i).toQ : ℝ) := by
  intro i
  have h : (L1164Lo i).toQ ≤ (L1164Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1164Hhi : ∀ i, ((L1164Cq i).toQ : ℝ) ≤ ((L1164Hi i).toQ : ℝ) := by
  intro i
  have h : (L1164Cq i).toQ ≤ (L1164Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1164Hwlo : ∀ i, ((L1164Cq i).toQ : ℝ) - ((L1164Lo i).toQ : ℝ) ≤ ((L1164Wq i).toQ : ℝ) := by
  intro i
  have h : (L1164Cq i).toQ - (L1164Lo i).toQ ≤ (L1164Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1164Hwhi : ∀ i, ((L1164Hi i).toQ : ℝ) - ((L1164Cq i).toQ : ℝ) ≤ ((L1164Wq i).toQ : ℝ) := by
  intro i
  have h : (L1164Hi i).toQ - (L1164Cq i).toQ ≤ (L1164Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1164Ctx : NLCtx L1164Cert :=
  mkCtx L1164Cert L1164Hlo L1164Hhi L1164Hwlo L1164Hwhi

/-- **The packed terminal accepts `L1164`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1164Term : pCheckTerm L1164W L1164Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1164TermPos : ∀ x ∈ L1164Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1164Ctx) L1164W_le L1164W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1164Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1164Shape pshapes_len)
    L1164Shape hpos hfoldPS L1164Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1164Bank {x : Fin 6 → ℝ} (hx : x ∈ L1164Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1164TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1165 -/

def L1165Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1165Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1165Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1165Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1165Cert : NLICert6 := mkRad2Cert L1165Lo L1165Hi L1165Cq L1165Wq

def L1165W : Fin 6 → PInt := rad2W L1165Cert

theorem L1165W_le : ∀ i, (L1165Cert.wq i).toQ ≤ (L1165W i).toQ := rad2W_le _

theorem L1165W_nonneg : ∀ i, 0 ≤ (L1165Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1165Wq i).toQ := by fin_cases i <;> norm_num [L1165Wq, QR.toQ]
  exact h

theorem L1165Shape : L1165Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1165Hlo : ∀ i, ((L1165Lo i).toQ : ℝ) ≤ ((L1165Cq i).toQ : ℝ) := by
  intro i
  have h : (L1165Lo i).toQ ≤ (L1165Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1165Hhi : ∀ i, ((L1165Cq i).toQ : ℝ) ≤ ((L1165Hi i).toQ : ℝ) := by
  intro i
  have h : (L1165Cq i).toQ ≤ (L1165Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1165Hwlo : ∀ i, ((L1165Cq i).toQ : ℝ) - ((L1165Lo i).toQ : ℝ) ≤ ((L1165Wq i).toQ : ℝ) := by
  intro i
  have h : (L1165Cq i).toQ - (L1165Lo i).toQ ≤ (L1165Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1165Hwhi : ∀ i, ((L1165Hi i).toQ : ℝ) - ((L1165Cq i).toQ : ℝ) ≤ ((L1165Wq i).toQ : ℝ) := by
  intro i
  have h : (L1165Hi i).toQ - (L1165Cq i).toQ ≤ (L1165Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1165Ctx : NLCtx L1165Cert :=
  mkCtx L1165Cert L1165Hlo L1165Hhi L1165Hwlo L1165Hwhi

/-- **The packed terminal accepts `L1165`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1165Term : pCheckTerm L1165W L1165Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1165TermPos : ∀ x ∈ L1165Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1165Ctx) L1165W_le L1165W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1165Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1165Shape pshapes_len)
    L1165Shape hpos hfoldPS L1165Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1165Bank {x : Fin 6 → ℝ} (hx : x ∈ L1165Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1165TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1166 -/

def L1166Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1166Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1166Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1166Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1166Cert : NLICert6 := mkRad2Cert L1166Lo L1166Hi L1166Cq L1166Wq

def L1166W : Fin 6 → PInt := rad2W L1166Cert

theorem L1166W_le : ∀ i, (L1166Cert.wq i).toQ ≤ (L1166W i).toQ := rad2W_le _

theorem L1166W_nonneg : ∀ i, 0 ≤ (L1166Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1166Wq i).toQ := by fin_cases i <;> norm_num [L1166Wq, QR.toQ]
  exact h

theorem L1166Shape : L1166Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1166Hlo : ∀ i, ((L1166Lo i).toQ : ℝ) ≤ ((L1166Cq i).toQ : ℝ) := by
  intro i
  have h : (L1166Lo i).toQ ≤ (L1166Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1166Hhi : ∀ i, ((L1166Cq i).toQ : ℝ) ≤ ((L1166Hi i).toQ : ℝ) := by
  intro i
  have h : (L1166Cq i).toQ ≤ (L1166Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1166Hwlo : ∀ i, ((L1166Cq i).toQ : ℝ) - ((L1166Lo i).toQ : ℝ) ≤ ((L1166Wq i).toQ : ℝ) := by
  intro i
  have h : (L1166Cq i).toQ - (L1166Lo i).toQ ≤ (L1166Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1166Hwhi : ∀ i, ((L1166Hi i).toQ : ℝ) - ((L1166Cq i).toQ : ℝ) ≤ ((L1166Wq i).toQ : ℝ) := by
  intro i
  have h : (L1166Hi i).toQ - (L1166Cq i).toQ ≤ (L1166Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1166Ctx : NLCtx L1166Cert :=
  mkCtx L1166Cert L1166Hlo L1166Hhi L1166Hwlo L1166Hwhi

/-- **The packed terminal accepts `L1166`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1166Term : pCheckTerm L1166W L1166Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1166TermPos : ∀ x ∈ L1166Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1166Ctx) L1166W_le L1166W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1166Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1166Shape pshapes_len)
    L1166Shape hpos hfoldPS L1166Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1166Bank {x : Fin 6 → ℝ} (hx : x ∈ L1166Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1166TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1167 -/

def L1167Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1167Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1167Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1167Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1167Cert : NLICert6 := mkRad2Cert L1167Lo L1167Hi L1167Cq L1167Wq

def L1167W : Fin 6 → PInt := rad2W L1167Cert

theorem L1167W_le : ∀ i, (L1167Cert.wq i).toQ ≤ (L1167W i).toQ := rad2W_le _

theorem L1167W_nonneg : ∀ i, 0 ≤ (L1167Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1167Wq i).toQ := by fin_cases i <;> norm_num [L1167Wq, QR.toQ]
  exact h

theorem L1167Shape : L1167Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1167Hlo : ∀ i, ((L1167Lo i).toQ : ℝ) ≤ ((L1167Cq i).toQ : ℝ) := by
  intro i
  have h : (L1167Lo i).toQ ≤ (L1167Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1167Hhi : ∀ i, ((L1167Cq i).toQ : ℝ) ≤ ((L1167Hi i).toQ : ℝ) := by
  intro i
  have h : (L1167Cq i).toQ ≤ (L1167Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1167Hwlo : ∀ i, ((L1167Cq i).toQ : ℝ) - ((L1167Lo i).toQ : ℝ) ≤ ((L1167Wq i).toQ : ℝ) := by
  intro i
  have h : (L1167Cq i).toQ - (L1167Lo i).toQ ≤ (L1167Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1167Hwhi : ∀ i, ((L1167Hi i).toQ : ℝ) - ((L1167Cq i).toQ : ℝ) ≤ ((L1167Wq i).toQ : ℝ) := by
  intro i
  have h : (L1167Hi i).toQ - (L1167Cq i).toQ ≤ (L1167Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1167Ctx : NLCtx L1167Cert :=
  mkCtx L1167Cert L1167Hlo L1167Hhi L1167Hwlo L1167Hwhi

/-- **The packed terminal accepts `L1167`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1167Term : pCheckTerm L1167W L1167Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1167TermPos : ∀ x ∈ L1167Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1167Ctx) L1167W_le L1167W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1167Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1167Shape pshapes_len)
    L1167Shape hpos hfoldPS L1167Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1167Bank {x : Fin 6 → ℝ} (hx : x ∈ L1167Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1167TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
