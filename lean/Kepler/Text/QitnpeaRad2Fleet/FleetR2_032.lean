/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_032 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0512 -/

def L0512Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0512Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0512Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0512Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0512Cert : NLICert6 := mkRad2Cert L0512Lo L0512Hi L0512Cq L0512Wq

def L0512W : Fin 6 → PInt := rad2W L0512Cert

theorem L0512W_le : ∀ i, (L0512Cert.wq i).toQ ≤ (L0512W i).toQ := rad2W_le _

theorem L0512W_nonneg : ∀ i, 0 ≤ (L0512Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0512Wq i).toQ := by fin_cases i <;> norm_num [L0512Wq, QR.toQ]
  exact h

theorem L0512Shape : L0512Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0512Hlo : ∀ i, ((L0512Lo i).toQ : ℝ) ≤ ((L0512Cq i).toQ : ℝ) := by
  intro i
  have h : (L0512Lo i).toQ ≤ (L0512Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0512Hhi : ∀ i, ((L0512Cq i).toQ : ℝ) ≤ ((L0512Hi i).toQ : ℝ) := by
  intro i
  have h : (L0512Cq i).toQ ≤ (L0512Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0512Hwlo : ∀ i, ((L0512Cq i).toQ : ℝ) - ((L0512Lo i).toQ : ℝ) ≤ ((L0512Wq i).toQ : ℝ) := by
  intro i
  have h : (L0512Cq i).toQ - (L0512Lo i).toQ ≤ (L0512Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0512Hwhi : ∀ i, ((L0512Hi i).toQ : ℝ) - ((L0512Cq i).toQ : ℝ) ≤ ((L0512Wq i).toQ : ℝ) := by
  intro i
  have h : (L0512Hi i).toQ - (L0512Cq i).toQ ≤ (L0512Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0512Ctx : NLCtx L0512Cert :=
  mkCtx L0512Cert L0512Hlo L0512Hhi L0512Hwlo L0512Hwhi

/-- **The packed terminal accepts `L0512`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0512Term : pCheckTerm L0512W L0512Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0512TermPos : ∀ x ∈ L0512Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0512Ctx) L0512W_le L0512W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0512Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0512Shape pshapes_len)
    L0512Shape hpos hfoldPS L0512Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0512Bank {x : Fin 6 → ℝ} (hx : x ∈ L0512Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0512TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0513 -/

def L0513Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0513Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0513Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0513Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0513Cert : NLICert6 := mkRad2Cert L0513Lo L0513Hi L0513Cq L0513Wq

def L0513W : Fin 6 → PInt := rad2W L0513Cert

theorem L0513W_le : ∀ i, (L0513Cert.wq i).toQ ≤ (L0513W i).toQ := rad2W_le _

theorem L0513W_nonneg : ∀ i, 0 ≤ (L0513Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0513Wq i).toQ := by fin_cases i <;> norm_num [L0513Wq, QR.toQ]
  exact h

theorem L0513Shape : L0513Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0513Hlo : ∀ i, ((L0513Lo i).toQ : ℝ) ≤ ((L0513Cq i).toQ : ℝ) := by
  intro i
  have h : (L0513Lo i).toQ ≤ (L0513Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0513Hhi : ∀ i, ((L0513Cq i).toQ : ℝ) ≤ ((L0513Hi i).toQ : ℝ) := by
  intro i
  have h : (L0513Cq i).toQ ≤ (L0513Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0513Hwlo : ∀ i, ((L0513Cq i).toQ : ℝ) - ((L0513Lo i).toQ : ℝ) ≤ ((L0513Wq i).toQ : ℝ) := by
  intro i
  have h : (L0513Cq i).toQ - (L0513Lo i).toQ ≤ (L0513Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0513Hwhi : ∀ i, ((L0513Hi i).toQ : ℝ) - ((L0513Cq i).toQ : ℝ) ≤ ((L0513Wq i).toQ : ℝ) := by
  intro i
  have h : (L0513Hi i).toQ - (L0513Cq i).toQ ≤ (L0513Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0513Ctx : NLCtx L0513Cert :=
  mkCtx L0513Cert L0513Hlo L0513Hhi L0513Hwlo L0513Hwhi

/-- **The packed terminal accepts `L0513`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0513Term : pCheckTerm L0513W L0513Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0513TermPos : ∀ x ∈ L0513Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0513Ctx) L0513W_le L0513W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0513Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0513Shape pshapes_len)
    L0513Shape hpos hfoldPS L0513Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0513Bank {x : Fin 6 → ℝ} (hx : x ∈ L0513Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0513TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0514 -/

def L0514Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0514Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0514Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(27951221 : Int), 9999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0514Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 9999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0514Cert : NLICert6 := mkRad2Cert L0514Lo L0514Hi L0514Cq L0514Wq

def L0514W : Fin 6 → PInt := rad2W L0514Cert

theorem L0514W_le : ∀ i, (L0514Cert.wq i).toQ ≤ (L0514W i).toQ := rad2W_le _

theorem L0514W_nonneg : ∀ i, 0 ≤ (L0514Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0514Wq i).toQ := by fin_cases i <;> norm_num [L0514Wq, QR.toQ]
  exact h

theorem L0514Shape : L0514Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0514Hlo : ∀ i, ((L0514Lo i).toQ : ℝ) ≤ ((L0514Cq i).toQ : ℝ) := by
  intro i
  have h : (L0514Lo i).toQ ≤ (L0514Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0514Hhi : ∀ i, ((L0514Cq i).toQ : ℝ) ≤ ((L0514Hi i).toQ : ℝ) := by
  intro i
  have h : (L0514Cq i).toQ ≤ (L0514Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0514Hwlo : ∀ i, ((L0514Cq i).toQ : ℝ) - ((L0514Lo i).toQ : ℝ) ≤ ((L0514Wq i).toQ : ℝ) := by
  intro i
  have h : (L0514Cq i).toQ - (L0514Lo i).toQ ≤ (L0514Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0514Hwhi : ∀ i, ((L0514Hi i).toQ : ℝ) - ((L0514Cq i).toQ : ℝ) ≤ ((L0514Wq i).toQ : ℝ) := by
  intro i
  have h : (L0514Hi i).toQ - (L0514Cq i).toQ ≤ (L0514Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0514Ctx : NLCtx L0514Cert :=
  mkCtx L0514Cert L0514Hlo L0514Hhi L0514Hwlo L0514Hwhi

/-- **The packed terminal accepts `L0514`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0514Term : pCheckTerm L0514W L0514Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0514TermPos : ∀ x ∈ L0514Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0514Ctx) L0514W_le L0514W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0514Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0514Shape pshapes_len)
    L0514Shape hpos hfoldPS L0514Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0514Bank {x : Fin 6 → ℝ} (hx : x ∈ L0514Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0514TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0515 -/

def L0515Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0515Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0515Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(5634651 : Int), 1999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0515Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 9999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0515Cert : NLICert6 := mkRad2Cert L0515Lo L0515Hi L0515Cq L0515Wq

def L0515W : Fin 6 → PInt := rad2W L0515Cert

theorem L0515W_le : ∀ i, (L0515Cert.wq i).toQ ≤ (L0515W i).toQ := rad2W_le _

theorem L0515W_nonneg : ∀ i, 0 ≤ (L0515Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0515Wq i).toQ := by fin_cases i <;> norm_num [L0515Wq, QR.toQ]
  exact h

theorem L0515Shape : L0515Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0515Hlo : ∀ i, ((L0515Lo i).toQ : ℝ) ≤ ((L0515Cq i).toQ : ℝ) := by
  intro i
  have h : (L0515Lo i).toQ ≤ (L0515Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0515Hhi : ∀ i, ((L0515Cq i).toQ : ℝ) ≤ ((L0515Hi i).toQ : ℝ) := by
  intro i
  have h : (L0515Cq i).toQ ≤ (L0515Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0515Hwlo : ∀ i, ((L0515Cq i).toQ : ℝ) - ((L0515Lo i).toQ : ℝ) ≤ ((L0515Wq i).toQ : ℝ) := by
  intro i
  have h : (L0515Cq i).toQ - (L0515Lo i).toQ ≤ (L0515Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0515Hwhi : ∀ i, ((L0515Hi i).toQ : ℝ) - ((L0515Cq i).toQ : ℝ) ≤ ((L0515Wq i).toQ : ℝ) := by
  intro i
  have h : (L0515Hi i).toQ - (L0515Cq i).toQ ≤ (L0515Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0515Ctx : NLCtx L0515Cert :=
  mkCtx L0515Cert L0515Hlo L0515Hhi L0515Hwlo L0515Hwhi

/-- **The packed terminal accepts `L0515`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0515Term : pCheckTerm L0515W L0515Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0515TermPos : ∀ x ∈ L0515Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0515Ctx) L0515W_le L0515W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0515Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0515Shape pshapes_len)
    L0515Shape hpos hfoldPS L0515Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0515Bank {x : Fin 6 → ℝ} (hx : x ∈ L0515Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0515TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0516 -/

def L0516Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0516Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0516Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0516Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0516Cert : NLICert6 := mkRad2Cert L0516Lo L0516Hi L0516Cq L0516Wq

def L0516W : Fin 6 → PInt := rad2W L0516Cert

theorem L0516W_le : ∀ i, (L0516Cert.wq i).toQ ≤ (L0516W i).toQ := rad2W_le _

theorem L0516W_nonneg : ∀ i, 0 ≤ (L0516Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0516Wq i).toQ := by fin_cases i <;> norm_num [L0516Wq, QR.toQ]
  exact h

theorem L0516Shape : L0516Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0516Hlo : ∀ i, ((L0516Lo i).toQ : ℝ) ≤ ((L0516Cq i).toQ : ℝ) := by
  intro i
  have h : (L0516Lo i).toQ ≤ (L0516Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0516Hhi : ∀ i, ((L0516Cq i).toQ : ℝ) ≤ ((L0516Hi i).toQ : ℝ) := by
  intro i
  have h : (L0516Cq i).toQ ≤ (L0516Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0516Hwlo : ∀ i, ((L0516Cq i).toQ : ℝ) - ((L0516Lo i).toQ : ℝ) ≤ ((L0516Wq i).toQ : ℝ) := by
  intro i
  have h : (L0516Cq i).toQ - (L0516Lo i).toQ ≤ (L0516Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0516Hwhi : ∀ i, ((L0516Hi i).toQ : ℝ) - ((L0516Cq i).toQ : ℝ) ≤ ((L0516Wq i).toQ : ℝ) := by
  intro i
  have h : (L0516Hi i).toQ - (L0516Cq i).toQ ≤ (L0516Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0516Ctx : NLCtx L0516Cert :=
  mkCtx L0516Cert L0516Hlo L0516Hhi L0516Hwlo L0516Hwhi

/-- **The packed terminal accepts `L0516`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0516Term : pCheckTerm L0516W L0516Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0516TermPos : ∀ x ∈ L0516Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0516Ctx) L0516W_le L0516W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0516Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0516Shape pshapes_len)
    L0516Shape hpos hfoldPS L0516Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0516Bank {x : Fin 6 → ℝ} (hx : x ∈ L0516Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0516TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0517 -/

def L0517Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0517Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0517Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0517Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0517Cert : NLICert6 := mkRad2Cert L0517Lo L0517Hi L0517Cq L0517Wq

def L0517W : Fin 6 → PInt := rad2W L0517Cert

theorem L0517W_le : ∀ i, (L0517Cert.wq i).toQ ≤ (L0517W i).toQ := rad2W_le _

theorem L0517W_nonneg : ∀ i, 0 ≤ (L0517Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0517Wq i).toQ := by fin_cases i <;> norm_num [L0517Wq, QR.toQ]
  exact h

theorem L0517Shape : L0517Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0517Hlo : ∀ i, ((L0517Lo i).toQ : ℝ) ≤ ((L0517Cq i).toQ : ℝ) := by
  intro i
  have h : (L0517Lo i).toQ ≤ (L0517Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0517Hhi : ∀ i, ((L0517Cq i).toQ : ℝ) ≤ ((L0517Hi i).toQ : ℝ) := by
  intro i
  have h : (L0517Cq i).toQ ≤ (L0517Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0517Hwlo : ∀ i, ((L0517Cq i).toQ : ℝ) - ((L0517Lo i).toQ : ℝ) ≤ ((L0517Wq i).toQ : ℝ) := by
  intro i
  have h : (L0517Cq i).toQ - (L0517Lo i).toQ ≤ (L0517Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0517Hwhi : ∀ i, ((L0517Hi i).toQ : ℝ) - ((L0517Cq i).toQ : ℝ) ≤ ((L0517Wq i).toQ : ℝ) := by
  intro i
  have h : (L0517Hi i).toQ - (L0517Cq i).toQ ≤ (L0517Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0517Ctx : NLCtx L0517Cert :=
  mkCtx L0517Cert L0517Hlo L0517Hhi L0517Hwlo L0517Hwhi

/-- **The packed terminal accepts `L0517`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0517Term : pCheckTerm L0517W L0517Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0517TermPos : ∀ x ∈ L0517Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0517Ctx) L0517W_le L0517W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0517Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0517Shape pshapes_len)
    L0517Shape hpos hfoldPS L0517Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0517Bank {x : Fin 6 → ℝ} (hx : x ∈ L0517Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0517TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0518 -/

def L0518Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0518Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0518Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(27951221 : Int), 9999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0518Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 9999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0518Cert : NLICert6 := mkRad2Cert L0518Lo L0518Hi L0518Cq L0518Wq

def L0518W : Fin 6 → PInt := rad2W L0518Cert

theorem L0518W_le : ∀ i, (L0518Cert.wq i).toQ ≤ (L0518W i).toQ := rad2W_le _

theorem L0518W_nonneg : ∀ i, 0 ≤ (L0518Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0518Wq i).toQ := by fin_cases i <;> norm_num [L0518Wq, QR.toQ]
  exact h

theorem L0518Shape : L0518Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0518Hlo : ∀ i, ((L0518Lo i).toQ : ℝ) ≤ ((L0518Cq i).toQ : ℝ) := by
  intro i
  have h : (L0518Lo i).toQ ≤ (L0518Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0518Hhi : ∀ i, ((L0518Cq i).toQ : ℝ) ≤ ((L0518Hi i).toQ : ℝ) := by
  intro i
  have h : (L0518Cq i).toQ ≤ (L0518Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0518Hwlo : ∀ i, ((L0518Cq i).toQ : ℝ) - ((L0518Lo i).toQ : ℝ) ≤ ((L0518Wq i).toQ : ℝ) := by
  intro i
  have h : (L0518Cq i).toQ - (L0518Lo i).toQ ≤ (L0518Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0518Hwhi : ∀ i, ((L0518Hi i).toQ : ℝ) - ((L0518Cq i).toQ : ℝ) ≤ ((L0518Wq i).toQ : ℝ) := by
  intro i
  have h : (L0518Hi i).toQ - (L0518Cq i).toQ ≤ (L0518Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0518Ctx : NLCtx L0518Cert :=
  mkCtx L0518Cert L0518Hlo L0518Hhi L0518Hwlo L0518Hwhi

/-- **The packed terminal accepts `L0518`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0518Term : pCheckTerm L0518W L0518Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0518TermPos : ∀ x ∈ L0518Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0518Ctx) L0518W_le L0518W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0518Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0518Shape pshapes_len)
    L0518Shape hpos hfoldPS L0518Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0518Bank {x : Fin 6 → ℝ} (hx : x ∈ L0518Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0518TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0519 -/

def L0519Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0519Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0519Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(5634651 : Int), 1999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0519Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 9999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0519Cert : NLICert6 := mkRad2Cert L0519Lo L0519Hi L0519Cq L0519Wq

def L0519W : Fin 6 → PInt := rad2W L0519Cert

theorem L0519W_le : ∀ i, (L0519Cert.wq i).toQ ≤ (L0519W i).toQ := rad2W_le _

theorem L0519W_nonneg : ∀ i, 0 ≤ (L0519Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0519Wq i).toQ := by fin_cases i <;> norm_num [L0519Wq, QR.toQ]
  exact h

theorem L0519Shape : L0519Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0519Hlo : ∀ i, ((L0519Lo i).toQ : ℝ) ≤ ((L0519Cq i).toQ : ℝ) := by
  intro i
  have h : (L0519Lo i).toQ ≤ (L0519Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0519Hhi : ∀ i, ((L0519Cq i).toQ : ℝ) ≤ ((L0519Hi i).toQ : ℝ) := by
  intro i
  have h : (L0519Cq i).toQ ≤ (L0519Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0519Hwlo : ∀ i, ((L0519Cq i).toQ : ℝ) - ((L0519Lo i).toQ : ℝ) ≤ ((L0519Wq i).toQ : ℝ) := by
  intro i
  have h : (L0519Cq i).toQ - (L0519Lo i).toQ ≤ (L0519Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0519Hwhi : ∀ i, ((L0519Hi i).toQ : ℝ) - ((L0519Cq i).toQ : ℝ) ≤ ((L0519Wq i).toQ : ℝ) := by
  intro i
  have h : (L0519Hi i).toQ - (L0519Cq i).toQ ≤ (L0519Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0519Ctx : NLCtx L0519Cert :=
  mkCtx L0519Cert L0519Hlo L0519Hhi L0519Hwlo L0519Hwhi

/-- **The packed terminal accepts `L0519`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0519Term : pCheckTerm L0519W L0519Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0519TermPos : ∀ x ∈ L0519Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0519Ctx) L0519W_le L0519W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0519Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0519Shape pshapes_len)
    L0519Shape hpos hfoldPS L0519Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0519Bank {x : Fin 6 → ℝ} (hx : x ∈ L0519Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0519TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0520 -/

def L0520Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0520Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0520Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0520Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0520Cert : NLICert6 := mkRad2Cert L0520Lo L0520Hi L0520Cq L0520Wq

def L0520W : Fin 6 → PInt := rad2W L0520Cert

theorem L0520W_le : ∀ i, (L0520Cert.wq i).toQ ≤ (L0520W i).toQ := rad2W_le _

theorem L0520W_nonneg : ∀ i, 0 ≤ (L0520Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0520Wq i).toQ := by fin_cases i <;> norm_num [L0520Wq, QR.toQ]
  exact h

theorem L0520Shape : L0520Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0520Hlo : ∀ i, ((L0520Lo i).toQ : ℝ) ≤ ((L0520Cq i).toQ : ℝ) := by
  intro i
  have h : (L0520Lo i).toQ ≤ (L0520Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0520Hhi : ∀ i, ((L0520Cq i).toQ : ℝ) ≤ ((L0520Hi i).toQ : ℝ) := by
  intro i
  have h : (L0520Cq i).toQ ≤ (L0520Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0520Hwlo : ∀ i, ((L0520Cq i).toQ : ℝ) - ((L0520Lo i).toQ : ℝ) ≤ ((L0520Wq i).toQ : ℝ) := by
  intro i
  have h : (L0520Cq i).toQ - (L0520Lo i).toQ ≤ (L0520Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0520Hwhi : ∀ i, ((L0520Hi i).toQ : ℝ) - ((L0520Cq i).toQ : ℝ) ≤ ((L0520Wq i).toQ : ℝ) := by
  intro i
  have h : (L0520Hi i).toQ - (L0520Cq i).toQ ≤ (L0520Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0520Ctx : NLCtx L0520Cert :=
  mkCtx L0520Cert L0520Hlo L0520Hhi L0520Hwlo L0520Hwhi

/-- **The packed terminal accepts `L0520`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0520Term : pCheckTerm L0520W L0520Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0520TermPos : ∀ x ∈ L0520Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0520Ctx) L0520W_le L0520W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0520Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0520Shape pshapes_len)
    L0520Shape hpos hfoldPS L0520Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0520Bank {x : Fin 6 → ℝ} (hx : x ∈ L0520Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0520TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0521 -/

def L0521Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0521Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0521Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0521Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0521Cert : NLICert6 := mkRad2Cert L0521Lo L0521Hi L0521Cq L0521Wq

def L0521W : Fin 6 → PInt := rad2W L0521Cert

theorem L0521W_le : ∀ i, (L0521Cert.wq i).toQ ≤ (L0521W i).toQ := rad2W_le _

theorem L0521W_nonneg : ∀ i, 0 ≤ (L0521Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0521Wq i).toQ := by fin_cases i <;> norm_num [L0521Wq, QR.toQ]
  exact h

theorem L0521Shape : L0521Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0521Hlo : ∀ i, ((L0521Lo i).toQ : ℝ) ≤ ((L0521Cq i).toQ : ℝ) := by
  intro i
  have h : (L0521Lo i).toQ ≤ (L0521Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0521Hhi : ∀ i, ((L0521Cq i).toQ : ℝ) ≤ ((L0521Hi i).toQ : ℝ) := by
  intro i
  have h : (L0521Cq i).toQ ≤ (L0521Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0521Hwlo : ∀ i, ((L0521Cq i).toQ : ℝ) - ((L0521Lo i).toQ : ℝ) ≤ ((L0521Wq i).toQ : ℝ) := by
  intro i
  have h : (L0521Cq i).toQ - (L0521Lo i).toQ ≤ (L0521Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0521Hwhi : ∀ i, ((L0521Hi i).toQ : ℝ) - ((L0521Cq i).toQ : ℝ) ≤ ((L0521Wq i).toQ : ℝ) := by
  intro i
  have h : (L0521Hi i).toQ - (L0521Cq i).toQ ≤ (L0521Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0521Ctx : NLCtx L0521Cert :=
  mkCtx L0521Cert L0521Hlo L0521Hhi L0521Hwlo L0521Hwhi

/-- **The packed terminal accepts `L0521`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0521Term : pCheckTerm L0521W L0521Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0521TermPos : ∀ x ∈ L0521Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0521Ctx) L0521W_le L0521W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0521Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0521Shape pshapes_len)
    L0521Shape hpos hfoldPS L0521Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0521Bank {x : Fin 6 → ℝ} (hx : x ∈ L0521Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0521TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0522 -/

def L0522Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0522Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0522Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0522Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0522Cert : NLICert6 := mkRad2Cert L0522Lo L0522Hi L0522Cq L0522Wq

def L0522W : Fin 6 → PInt := rad2W L0522Cert

theorem L0522W_le : ∀ i, (L0522Cert.wq i).toQ ≤ (L0522W i).toQ := rad2W_le _

theorem L0522W_nonneg : ∀ i, 0 ≤ (L0522Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0522Wq i).toQ := by fin_cases i <;> norm_num [L0522Wq, QR.toQ]
  exact h

theorem L0522Shape : L0522Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0522Hlo : ∀ i, ((L0522Lo i).toQ : ℝ) ≤ ((L0522Cq i).toQ : ℝ) := by
  intro i
  have h : (L0522Lo i).toQ ≤ (L0522Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0522Hhi : ∀ i, ((L0522Cq i).toQ : ℝ) ≤ ((L0522Hi i).toQ : ℝ) := by
  intro i
  have h : (L0522Cq i).toQ ≤ (L0522Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0522Hwlo : ∀ i, ((L0522Cq i).toQ : ℝ) - ((L0522Lo i).toQ : ℝ) ≤ ((L0522Wq i).toQ : ℝ) := by
  intro i
  have h : (L0522Cq i).toQ - (L0522Lo i).toQ ≤ (L0522Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0522Hwhi : ∀ i, ((L0522Hi i).toQ : ℝ) - ((L0522Cq i).toQ : ℝ) ≤ ((L0522Wq i).toQ : ℝ) := by
  intro i
  have h : (L0522Hi i).toQ - (L0522Cq i).toQ ≤ (L0522Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0522Ctx : NLCtx L0522Cert :=
  mkCtx L0522Cert L0522Hlo L0522Hhi L0522Hwlo L0522Hwhi

/-- **The packed terminal accepts `L0522`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0522Term : pCheckTerm L0522W L0522Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0522TermPos : ∀ x ∈ L0522Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0522Ctx) L0522W_le L0522W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0522Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0522Shape pshapes_len)
    L0522Shape hpos hfoldPS L0522Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0522Bank {x : Fin 6 → ℝ} (hx : x ∈ L0522Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0522TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0523 -/

def L0523Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0523Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0523Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0523Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0523Cert : NLICert6 := mkRad2Cert L0523Lo L0523Hi L0523Cq L0523Wq

def L0523W : Fin 6 → PInt := rad2W L0523Cert

theorem L0523W_le : ∀ i, (L0523Cert.wq i).toQ ≤ (L0523W i).toQ := rad2W_le _

theorem L0523W_nonneg : ∀ i, 0 ≤ (L0523Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0523Wq i).toQ := by fin_cases i <;> norm_num [L0523Wq, QR.toQ]
  exact h

theorem L0523Shape : L0523Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0523Hlo : ∀ i, ((L0523Lo i).toQ : ℝ) ≤ ((L0523Cq i).toQ : ℝ) := by
  intro i
  have h : (L0523Lo i).toQ ≤ (L0523Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0523Hhi : ∀ i, ((L0523Cq i).toQ : ℝ) ≤ ((L0523Hi i).toQ : ℝ) := by
  intro i
  have h : (L0523Cq i).toQ ≤ (L0523Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0523Hwlo : ∀ i, ((L0523Cq i).toQ : ℝ) - ((L0523Lo i).toQ : ℝ) ≤ ((L0523Wq i).toQ : ℝ) := by
  intro i
  have h : (L0523Cq i).toQ - (L0523Lo i).toQ ≤ (L0523Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0523Hwhi : ∀ i, ((L0523Hi i).toQ : ℝ) - ((L0523Cq i).toQ : ℝ) ≤ ((L0523Wq i).toQ : ℝ) := by
  intro i
  have h : (L0523Hi i).toQ - (L0523Cq i).toQ ≤ (L0523Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0523Ctx : NLCtx L0523Cert :=
  mkCtx L0523Cert L0523Hlo L0523Hhi L0523Hwlo L0523Hwhi

/-- **The packed terminal accepts `L0523`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0523Term : pCheckTerm L0523W L0523Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0523TermPos : ∀ x ∈ L0523Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0523Ctx) L0523W_le L0523W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0523Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0523Shape pshapes_len)
    L0523Shape hpos hfoldPS L0523Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0523Bank {x : Fin 6 → ℝ} (hx : x ∈ L0523Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0523TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0524 -/

def L0524Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0524Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0524Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0524Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0524Cert : NLICert6 := mkRad2Cert L0524Lo L0524Hi L0524Cq L0524Wq

def L0524W : Fin 6 → PInt := rad2W L0524Cert

theorem L0524W_le : ∀ i, (L0524Cert.wq i).toQ ≤ (L0524W i).toQ := rad2W_le _

theorem L0524W_nonneg : ∀ i, 0 ≤ (L0524Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0524Wq i).toQ := by fin_cases i <;> norm_num [L0524Wq, QR.toQ]
  exact h

theorem L0524Shape : L0524Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0524Hlo : ∀ i, ((L0524Lo i).toQ : ℝ) ≤ ((L0524Cq i).toQ : ℝ) := by
  intro i
  have h : (L0524Lo i).toQ ≤ (L0524Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0524Hhi : ∀ i, ((L0524Cq i).toQ : ℝ) ≤ ((L0524Hi i).toQ : ℝ) := by
  intro i
  have h : (L0524Cq i).toQ ≤ (L0524Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0524Hwlo : ∀ i, ((L0524Cq i).toQ : ℝ) - ((L0524Lo i).toQ : ℝ) ≤ ((L0524Wq i).toQ : ℝ) := by
  intro i
  have h : (L0524Cq i).toQ - (L0524Lo i).toQ ≤ (L0524Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0524Hwhi : ∀ i, ((L0524Hi i).toQ : ℝ) - ((L0524Cq i).toQ : ℝ) ≤ ((L0524Wq i).toQ : ℝ) := by
  intro i
  have h : (L0524Hi i).toQ - (L0524Cq i).toQ ≤ (L0524Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0524Ctx : NLCtx L0524Cert :=
  mkCtx L0524Cert L0524Hlo L0524Hhi L0524Hwlo L0524Hwhi

/-- **The packed terminal accepts `L0524`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0524Term : pCheckTerm L0524W L0524Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0524TermPos : ∀ x ∈ L0524Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0524Ctx) L0524W_le L0524W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0524Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0524Shape pshapes_len)
    L0524Shape hpos hfoldPS L0524Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0524Bank {x : Fin 6 → ℝ} (hx : x ∈ L0524Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0524TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0525 -/

def L0525Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0525Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0525Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0525Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0525Cert : NLICert6 := mkRad2Cert L0525Lo L0525Hi L0525Cq L0525Wq

def L0525W : Fin 6 → PInt := rad2W L0525Cert

theorem L0525W_le : ∀ i, (L0525Cert.wq i).toQ ≤ (L0525W i).toQ := rad2W_le _

theorem L0525W_nonneg : ∀ i, 0 ≤ (L0525Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0525Wq i).toQ := by fin_cases i <;> norm_num [L0525Wq, QR.toQ]
  exact h

theorem L0525Shape : L0525Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0525Hlo : ∀ i, ((L0525Lo i).toQ : ℝ) ≤ ((L0525Cq i).toQ : ℝ) := by
  intro i
  have h : (L0525Lo i).toQ ≤ (L0525Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0525Hhi : ∀ i, ((L0525Cq i).toQ : ℝ) ≤ ((L0525Hi i).toQ : ℝ) := by
  intro i
  have h : (L0525Cq i).toQ ≤ (L0525Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0525Hwlo : ∀ i, ((L0525Cq i).toQ : ℝ) - ((L0525Lo i).toQ : ℝ) ≤ ((L0525Wq i).toQ : ℝ) := by
  intro i
  have h : (L0525Cq i).toQ - (L0525Lo i).toQ ≤ (L0525Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0525Hwhi : ∀ i, ((L0525Hi i).toQ : ℝ) - ((L0525Cq i).toQ : ℝ) ≤ ((L0525Wq i).toQ : ℝ) := by
  intro i
  have h : (L0525Hi i).toQ - (L0525Cq i).toQ ≤ (L0525Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0525Ctx : NLCtx L0525Cert :=
  mkCtx L0525Cert L0525Hlo L0525Hhi L0525Hwlo L0525Hwhi

/-- **The packed terminal accepts `L0525`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0525Term : pCheckTerm L0525W L0525Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0525TermPos : ∀ x ∈ L0525Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0525Ctx) L0525W_le L0525W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0525Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0525Shape pshapes_len)
    L0525Shape hpos hfoldPS L0525Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0525Bank {x : Fin 6 → ℝ} (hx : x ∈ L0525Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0525TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0526 -/

def L0526Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0526Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0526Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0526Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0526Cert : NLICert6 := mkRad2Cert L0526Lo L0526Hi L0526Cq L0526Wq

def L0526W : Fin 6 → PInt := rad2W L0526Cert

theorem L0526W_le : ∀ i, (L0526Cert.wq i).toQ ≤ (L0526W i).toQ := rad2W_le _

theorem L0526W_nonneg : ∀ i, 0 ≤ (L0526Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0526Wq i).toQ := by fin_cases i <;> norm_num [L0526Wq, QR.toQ]
  exact h

theorem L0526Shape : L0526Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0526Hlo : ∀ i, ((L0526Lo i).toQ : ℝ) ≤ ((L0526Cq i).toQ : ℝ) := by
  intro i
  have h : (L0526Lo i).toQ ≤ (L0526Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0526Hhi : ∀ i, ((L0526Cq i).toQ : ℝ) ≤ ((L0526Hi i).toQ : ℝ) := by
  intro i
  have h : (L0526Cq i).toQ ≤ (L0526Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0526Hwlo : ∀ i, ((L0526Cq i).toQ : ℝ) - ((L0526Lo i).toQ : ℝ) ≤ ((L0526Wq i).toQ : ℝ) := by
  intro i
  have h : (L0526Cq i).toQ - (L0526Lo i).toQ ≤ (L0526Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0526Hwhi : ∀ i, ((L0526Hi i).toQ : ℝ) - ((L0526Cq i).toQ : ℝ) ≤ ((L0526Wq i).toQ : ℝ) := by
  intro i
  have h : (L0526Hi i).toQ - (L0526Cq i).toQ ≤ (L0526Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0526Ctx : NLCtx L0526Cert :=
  mkCtx L0526Cert L0526Hlo L0526Hhi L0526Hwlo L0526Hwhi

/-- **The packed terminal accepts `L0526`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0526Term : pCheckTerm L0526W L0526Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0526TermPos : ∀ x ∈ L0526Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0526Ctx) L0526W_le L0526W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0526Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0526Shape pshapes_len)
    L0526Shape hpos hfoldPS L0526Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0526Bank {x : Fin 6 → ℝ} (hx : x ∈ L0526Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0526TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0527 -/

def L0527Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0527Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0527Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0527Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0527Cert : NLICert6 := mkRad2Cert L0527Lo L0527Hi L0527Cq L0527Wq

def L0527W : Fin 6 → PInt := rad2W L0527Cert

theorem L0527W_le : ∀ i, (L0527Cert.wq i).toQ ≤ (L0527W i).toQ := rad2W_le _

theorem L0527W_nonneg : ∀ i, 0 ≤ (L0527Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0527Wq i).toQ := by fin_cases i <;> norm_num [L0527Wq, QR.toQ]
  exact h

theorem L0527Shape : L0527Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0527Hlo : ∀ i, ((L0527Lo i).toQ : ℝ) ≤ ((L0527Cq i).toQ : ℝ) := by
  intro i
  have h : (L0527Lo i).toQ ≤ (L0527Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0527Hhi : ∀ i, ((L0527Cq i).toQ : ℝ) ≤ ((L0527Hi i).toQ : ℝ) := by
  intro i
  have h : (L0527Cq i).toQ ≤ (L0527Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0527Hwlo : ∀ i, ((L0527Cq i).toQ : ℝ) - ((L0527Lo i).toQ : ℝ) ≤ ((L0527Wq i).toQ : ℝ) := by
  intro i
  have h : (L0527Cq i).toQ - (L0527Lo i).toQ ≤ (L0527Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0527Hwhi : ∀ i, ((L0527Hi i).toQ : ℝ) - ((L0527Cq i).toQ : ℝ) ≤ ((L0527Wq i).toQ : ℝ) := by
  intro i
  have h : (L0527Hi i).toQ - (L0527Cq i).toQ ≤ (L0527Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0527Ctx : NLCtx L0527Cert :=
  mkCtx L0527Cert L0527Hlo L0527Hhi L0527Hwlo L0527Hwhi

/-- **The packed terminal accepts `L0527`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0527Term : pCheckTerm L0527W L0527Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0527TermPos : ∀ x ∈ L0527Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0527Ctx) L0527W_le L0527W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0527Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0527Shape pshapes_len)
    L0527Shape hpos hfoldPS L0527Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0527Bank {x : Fin 6 → ℝ} (hx : x ∈ L0527Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0527TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
