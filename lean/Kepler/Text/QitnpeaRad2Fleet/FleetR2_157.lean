/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_157 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2512 -/

def L2512Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2512Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2512Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2512Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2512Cert : NLICert6 := mkRad2Cert L2512Lo L2512Hi L2512Cq L2512Wq

def L2512W : Fin 6 → PInt := rad2W L2512Cert

theorem L2512W_le : ∀ i, (L2512Cert.wq i).toQ ≤ (L2512W i).toQ := rad2W_le _

theorem L2512W_nonneg : ∀ i, 0 ≤ (L2512Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2512Wq i).toQ := by fin_cases i <;> norm_num [L2512Wq, QR.toQ]
  exact h

theorem L2512Shape : L2512Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2512Hlo : ∀ i, ((L2512Lo i).toQ : ℝ) ≤ ((L2512Cq i).toQ : ℝ) := by
  intro i
  have h : (L2512Lo i).toQ ≤ (L2512Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2512Hhi : ∀ i, ((L2512Cq i).toQ : ℝ) ≤ ((L2512Hi i).toQ : ℝ) := by
  intro i
  have h : (L2512Cq i).toQ ≤ (L2512Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2512Hwlo : ∀ i, ((L2512Cq i).toQ : ℝ) - ((L2512Lo i).toQ : ℝ) ≤ ((L2512Wq i).toQ : ℝ) := by
  intro i
  have h : (L2512Cq i).toQ - (L2512Lo i).toQ ≤ (L2512Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2512Hwhi : ∀ i, ((L2512Hi i).toQ : ℝ) - ((L2512Cq i).toQ : ℝ) ≤ ((L2512Wq i).toQ : ℝ) := by
  intro i
  have h : (L2512Hi i).toQ - (L2512Cq i).toQ ≤ (L2512Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2512Ctx : NLCtx L2512Cert :=
  mkCtx L2512Cert L2512Hlo L2512Hhi L2512Hwlo L2512Hwhi

/-- **The packed terminal accepts `L2512`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2512Term : pCheckTerm L2512W L2512Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2512TermPos : ∀ x ∈ L2512Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2512Ctx) L2512W_le L2512W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2512Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2512Shape pshapes_len)
    L2512Shape hpos hfoldPS L2512Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2512Bank {x : Fin 6 → ℝ} (hx : x ∈ L2512Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2512TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2513 -/

def L2513Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2513Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2513Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2513Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2513Cert : NLICert6 := mkRad2Cert L2513Lo L2513Hi L2513Cq L2513Wq

def L2513W : Fin 6 → PInt := rad2W L2513Cert

theorem L2513W_le : ∀ i, (L2513Cert.wq i).toQ ≤ (L2513W i).toQ := rad2W_le _

theorem L2513W_nonneg : ∀ i, 0 ≤ (L2513Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2513Wq i).toQ := by fin_cases i <;> norm_num [L2513Wq, QR.toQ]
  exact h

theorem L2513Shape : L2513Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2513Hlo : ∀ i, ((L2513Lo i).toQ : ℝ) ≤ ((L2513Cq i).toQ : ℝ) := by
  intro i
  have h : (L2513Lo i).toQ ≤ (L2513Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2513Hhi : ∀ i, ((L2513Cq i).toQ : ℝ) ≤ ((L2513Hi i).toQ : ℝ) := by
  intro i
  have h : (L2513Cq i).toQ ≤ (L2513Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2513Hwlo : ∀ i, ((L2513Cq i).toQ : ℝ) - ((L2513Lo i).toQ : ℝ) ≤ ((L2513Wq i).toQ : ℝ) := by
  intro i
  have h : (L2513Cq i).toQ - (L2513Lo i).toQ ≤ (L2513Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2513Hwhi : ∀ i, ((L2513Hi i).toQ : ℝ) - ((L2513Cq i).toQ : ℝ) ≤ ((L2513Wq i).toQ : ℝ) := by
  intro i
  have h : (L2513Hi i).toQ - (L2513Cq i).toQ ≤ (L2513Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2513Ctx : NLCtx L2513Cert :=
  mkCtx L2513Cert L2513Hlo L2513Hhi L2513Hwlo L2513Hwhi

/-- **The packed terminal accepts `L2513`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2513Term : pCheckTerm L2513W L2513Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2513TermPos : ∀ x ∈ L2513Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2513Ctx) L2513W_le L2513W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2513Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2513Shape pshapes_len)
    L2513Shape hpos hfoldPS L2513Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2513Bank {x : Fin 6 → ℝ} (hx : x ∈ L2513Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2513TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2514 -/

def L2514Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2514Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2514Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2514Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2514Cert : NLICert6 := mkRad2Cert L2514Lo L2514Hi L2514Cq L2514Wq

def L2514W : Fin 6 → PInt := rad2W L2514Cert

theorem L2514W_le : ∀ i, (L2514Cert.wq i).toQ ≤ (L2514W i).toQ := rad2W_le _

theorem L2514W_nonneg : ∀ i, 0 ≤ (L2514Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2514Wq i).toQ := by fin_cases i <;> norm_num [L2514Wq, QR.toQ]
  exact h

theorem L2514Shape : L2514Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2514Hlo : ∀ i, ((L2514Lo i).toQ : ℝ) ≤ ((L2514Cq i).toQ : ℝ) := by
  intro i
  have h : (L2514Lo i).toQ ≤ (L2514Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2514Hhi : ∀ i, ((L2514Cq i).toQ : ℝ) ≤ ((L2514Hi i).toQ : ℝ) := by
  intro i
  have h : (L2514Cq i).toQ ≤ (L2514Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2514Hwlo : ∀ i, ((L2514Cq i).toQ : ℝ) - ((L2514Lo i).toQ : ℝ) ≤ ((L2514Wq i).toQ : ℝ) := by
  intro i
  have h : (L2514Cq i).toQ - (L2514Lo i).toQ ≤ (L2514Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2514Hwhi : ∀ i, ((L2514Hi i).toQ : ℝ) - ((L2514Cq i).toQ : ℝ) ≤ ((L2514Wq i).toQ : ℝ) := by
  intro i
  have h : (L2514Hi i).toQ - (L2514Cq i).toQ ≤ (L2514Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2514Ctx : NLCtx L2514Cert :=
  mkCtx L2514Cert L2514Hlo L2514Hhi L2514Hwlo L2514Hwhi

/-- **The packed terminal accepts `L2514`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2514Term : pCheckTerm L2514W L2514Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2514TermPos : ∀ x ∈ L2514Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2514Ctx) L2514W_le L2514W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2514Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2514Shape pshapes_len)
    L2514Shape hpos hfoldPS L2514Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2514Bank {x : Fin 6 → ℝ} (hx : x ∈ L2514Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2514TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2515 -/

def L2515Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2515Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2515Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2515Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2515Cert : NLICert6 := mkRad2Cert L2515Lo L2515Hi L2515Cq L2515Wq

def L2515W : Fin 6 → PInt := rad2W L2515Cert

theorem L2515W_le : ∀ i, (L2515Cert.wq i).toQ ≤ (L2515W i).toQ := rad2W_le _

theorem L2515W_nonneg : ∀ i, 0 ≤ (L2515Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2515Wq i).toQ := by fin_cases i <;> norm_num [L2515Wq, QR.toQ]
  exact h

theorem L2515Shape : L2515Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2515Hlo : ∀ i, ((L2515Lo i).toQ : ℝ) ≤ ((L2515Cq i).toQ : ℝ) := by
  intro i
  have h : (L2515Lo i).toQ ≤ (L2515Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2515Hhi : ∀ i, ((L2515Cq i).toQ : ℝ) ≤ ((L2515Hi i).toQ : ℝ) := by
  intro i
  have h : (L2515Cq i).toQ ≤ (L2515Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2515Hwlo : ∀ i, ((L2515Cq i).toQ : ℝ) - ((L2515Lo i).toQ : ℝ) ≤ ((L2515Wq i).toQ : ℝ) := by
  intro i
  have h : (L2515Cq i).toQ - (L2515Lo i).toQ ≤ (L2515Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2515Hwhi : ∀ i, ((L2515Hi i).toQ : ℝ) - ((L2515Cq i).toQ : ℝ) ≤ ((L2515Wq i).toQ : ℝ) := by
  intro i
  have h : (L2515Hi i).toQ - (L2515Cq i).toQ ≤ (L2515Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2515Ctx : NLCtx L2515Cert :=
  mkCtx L2515Cert L2515Hlo L2515Hhi L2515Hwlo L2515Hwhi

/-- **The packed terminal accepts `L2515`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2515Term : pCheckTerm L2515W L2515Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2515TermPos : ∀ x ∈ L2515Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2515Ctx) L2515W_le L2515W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2515Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2515Shape pshapes_len)
    L2515Shape hpos hfoldPS L2515Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2515Bank {x : Fin 6 → ℝ} (hx : x ∈ L2515Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2515TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2516 -/

def L2516Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2516Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2516Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2516Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2516Cert : NLICert6 := mkRad2Cert L2516Lo L2516Hi L2516Cq L2516Wq

def L2516W : Fin 6 → PInt := rad2W L2516Cert

theorem L2516W_le : ∀ i, (L2516Cert.wq i).toQ ≤ (L2516W i).toQ := rad2W_le _

theorem L2516W_nonneg : ∀ i, 0 ≤ (L2516Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2516Wq i).toQ := by fin_cases i <;> norm_num [L2516Wq, QR.toQ]
  exact h

theorem L2516Shape : L2516Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2516Hlo : ∀ i, ((L2516Lo i).toQ : ℝ) ≤ ((L2516Cq i).toQ : ℝ) := by
  intro i
  have h : (L2516Lo i).toQ ≤ (L2516Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2516Hhi : ∀ i, ((L2516Cq i).toQ : ℝ) ≤ ((L2516Hi i).toQ : ℝ) := by
  intro i
  have h : (L2516Cq i).toQ ≤ (L2516Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2516Hwlo : ∀ i, ((L2516Cq i).toQ : ℝ) - ((L2516Lo i).toQ : ℝ) ≤ ((L2516Wq i).toQ : ℝ) := by
  intro i
  have h : (L2516Cq i).toQ - (L2516Lo i).toQ ≤ (L2516Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2516Hwhi : ∀ i, ((L2516Hi i).toQ : ℝ) - ((L2516Cq i).toQ : ℝ) ≤ ((L2516Wq i).toQ : ℝ) := by
  intro i
  have h : (L2516Hi i).toQ - (L2516Cq i).toQ ≤ (L2516Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2516Ctx : NLCtx L2516Cert :=
  mkCtx L2516Cert L2516Hlo L2516Hhi L2516Hwlo L2516Hwhi

/-- **The packed terminal accepts `L2516`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2516Term : pCheckTerm L2516W L2516Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2516TermPos : ∀ x ∈ L2516Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2516Ctx) L2516W_le L2516W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2516Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2516Shape pshapes_len)
    L2516Shape hpos hfoldPS L2516Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2516Bank {x : Fin 6 → ℝ} (hx : x ∈ L2516Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2516TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2517 -/

def L2517Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2517Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2517Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2517Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2517Cert : NLICert6 := mkRad2Cert L2517Lo L2517Hi L2517Cq L2517Wq

def L2517W : Fin 6 → PInt := rad2W L2517Cert

theorem L2517W_le : ∀ i, (L2517Cert.wq i).toQ ≤ (L2517W i).toQ := rad2W_le _

theorem L2517W_nonneg : ∀ i, 0 ≤ (L2517Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2517Wq i).toQ := by fin_cases i <;> norm_num [L2517Wq, QR.toQ]
  exact h

theorem L2517Shape : L2517Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2517Hlo : ∀ i, ((L2517Lo i).toQ : ℝ) ≤ ((L2517Cq i).toQ : ℝ) := by
  intro i
  have h : (L2517Lo i).toQ ≤ (L2517Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2517Hhi : ∀ i, ((L2517Cq i).toQ : ℝ) ≤ ((L2517Hi i).toQ : ℝ) := by
  intro i
  have h : (L2517Cq i).toQ ≤ (L2517Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2517Hwlo : ∀ i, ((L2517Cq i).toQ : ℝ) - ((L2517Lo i).toQ : ℝ) ≤ ((L2517Wq i).toQ : ℝ) := by
  intro i
  have h : (L2517Cq i).toQ - (L2517Lo i).toQ ≤ (L2517Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2517Hwhi : ∀ i, ((L2517Hi i).toQ : ℝ) - ((L2517Cq i).toQ : ℝ) ≤ ((L2517Wq i).toQ : ℝ) := by
  intro i
  have h : (L2517Hi i).toQ - (L2517Cq i).toQ ≤ (L2517Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2517Ctx : NLCtx L2517Cert :=
  mkCtx L2517Cert L2517Hlo L2517Hhi L2517Hwlo L2517Hwhi

/-- **The packed terminal accepts `L2517`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2517Term : pCheckTerm L2517W L2517Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2517TermPos : ∀ x ∈ L2517Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2517Ctx) L2517W_le L2517W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2517Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2517Shape pshapes_len)
    L2517Shape hpos hfoldPS L2517Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2517Bank {x : Fin 6 → ℝ} (hx : x ∈ L2517Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2517TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2518 -/

def L2518Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2518Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2518Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2518Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2518Cert : NLICert6 := mkRad2Cert L2518Lo L2518Hi L2518Cq L2518Wq

def L2518W : Fin 6 → PInt := rad2W L2518Cert

theorem L2518W_le : ∀ i, (L2518Cert.wq i).toQ ≤ (L2518W i).toQ := rad2W_le _

theorem L2518W_nonneg : ∀ i, 0 ≤ (L2518Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2518Wq i).toQ := by fin_cases i <;> norm_num [L2518Wq, QR.toQ]
  exact h

theorem L2518Shape : L2518Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2518Hlo : ∀ i, ((L2518Lo i).toQ : ℝ) ≤ ((L2518Cq i).toQ : ℝ) := by
  intro i
  have h : (L2518Lo i).toQ ≤ (L2518Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2518Hhi : ∀ i, ((L2518Cq i).toQ : ℝ) ≤ ((L2518Hi i).toQ : ℝ) := by
  intro i
  have h : (L2518Cq i).toQ ≤ (L2518Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2518Hwlo : ∀ i, ((L2518Cq i).toQ : ℝ) - ((L2518Lo i).toQ : ℝ) ≤ ((L2518Wq i).toQ : ℝ) := by
  intro i
  have h : (L2518Cq i).toQ - (L2518Lo i).toQ ≤ (L2518Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2518Hwhi : ∀ i, ((L2518Hi i).toQ : ℝ) - ((L2518Cq i).toQ : ℝ) ≤ ((L2518Wq i).toQ : ℝ) := by
  intro i
  have h : (L2518Hi i).toQ - (L2518Cq i).toQ ≤ (L2518Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2518Ctx : NLCtx L2518Cert :=
  mkCtx L2518Cert L2518Hlo L2518Hhi L2518Hwlo L2518Hwhi

/-- **The packed terminal accepts `L2518`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2518Term : pCheckTerm L2518W L2518Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2518TermPos : ∀ x ∈ L2518Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2518Ctx) L2518W_le L2518W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2518Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2518Shape pshapes_len)
    L2518Shape hpos hfoldPS L2518Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2518Bank {x : Fin 6 → ℝ} (hx : x ∈ L2518Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2518TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2519 -/

def L2519Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2519Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2519Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2519Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2519Cert : NLICert6 := mkRad2Cert L2519Lo L2519Hi L2519Cq L2519Wq

def L2519W : Fin 6 → PInt := rad2W L2519Cert

theorem L2519W_le : ∀ i, (L2519Cert.wq i).toQ ≤ (L2519W i).toQ := rad2W_le _

theorem L2519W_nonneg : ∀ i, 0 ≤ (L2519Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2519Wq i).toQ := by fin_cases i <;> norm_num [L2519Wq, QR.toQ]
  exact h

theorem L2519Shape : L2519Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2519Hlo : ∀ i, ((L2519Lo i).toQ : ℝ) ≤ ((L2519Cq i).toQ : ℝ) := by
  intro i
  have h : (L2519Lo i).toQ ≤ (L2519Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2519Hhi : ∀ i, ((L2519Cq i).toQ : ℝ) ≤ ((L2519Hi i).toQ : ℝ) := by
  intro i
  have h : (L2519Cq i).toQ ≤ (L2519Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2519Hwlo : ∀ i, ((L2519Cq i).toQ : ℝ) - ((L2519Lo i).toQ : ℝ) ≤ ((L2519Wq i).toQ : ℝ) := by
  intro i
  have h : (L2519Cq i).toQ - (L2519Lo i).toQ ≤ (L2519Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2519Hwhi : ∀ i, ((L2519Hi i).toQ : ℝ) - ((L2519Cq i).toQ : ℝ) ≤ ((L2519Wq i).toQ : ℝ) := by
  intro i
  have h : (L2519Hi i).toQ - (L2519Cq i).toQ ≤ (L2519Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2519Ctx : NLCtx L2519Cert :=
  mkCtx L2519Cert L2519Hlo L2519Hhi L2519Hwlo L2519Hwhi

/-- **The packed terminal accepts `L2519`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2519Term : pCheckTerm L2519W L2519Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2519TermPos : ∀ x ∈ L2519Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2519Ctx) L2519W_le L2519W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2519Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2519Shape pshapes_len)
    L2519Shape hpos hfoldPS L2519Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2519Bank {x : Fin 6 → ℝ} (hx : x ∈ L2519Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2519TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2520 -/

def L2520Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2520Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2520Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2520Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2520Cert : NLICert6 := mkRad2Cert L2520Lo L2520Hi L2520Cq L2520Wq

def L2520W : Fin 6 → PInt := rad2W L2520Cert

theorem L2520W_le : ∀ i, (L2520Cert.wq i).toQ ≤ (L2520W i).toQ := rad2W_le _

theorem L2520W_nonneg : ∀ i, 0 ≤ (L2520Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2520Wq i).toQ := by fin_cases i <;> norm_num [L2520Wq, QR.toQ]
  exact h

theorem L2520Shape : L2520Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2520Hlo : ∀ i, ((L2520Lo i).toQ : ℝ) ≤ ((L2520Cq i).toQ : ℝ) := by
  intro i
  have h : (L2520Lo i).toQ ≤ (L2520Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2520Hhi : ∀ i, ((L2520Cq i).toQ : ℝ) ≤ ((L2520Hi i).toQ : ℝ) := by
  intro i
  have h : (L2520Cq i).toQ ≤ (L2520Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2520Hwlo : ∀ i, ((L2520Cq i).toQ : ℝ) - ((L2520Lo i).toQ : ℝ) ≤ ((L2520Wq i).toQ : ℝ) := by
  intro i
  have h : (L2520Cq i).toQ - (L2520Lo i).toQ ≤ (L2520Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2520Hwhi : ∀ i, ((L2520Hi i).toQ : ℝ) - ((L2520Cq i).toQ : ℝ) ≤ ((L2520Wq i).toQ : ℝ) := by
  intro i
  have h : (L2520Hi i).toQ - (L2520Cq i).toQ ≤ (L2520Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2520Ctx : NLCtx L2520Cert :=
  mkCtx L2520Cert L2520Hlo L2520Hhi L2520Hwlo L2520Hwhi

/-- **The packed terminal accepts `L2520`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2520Term : pCheckTerm L2520W L2520Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2520TermPos : ∀ x ∈ L2520Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2520Ctx) L2520W_le L2520W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2520Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2520Shape pshapes_len)
    L2520Shape hpos hfoldPS L2520Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2520Bank {x : Fin 6 → ℝ} (hx : x ∈ L2520Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2520TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2521 -/

def L2521Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2521Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2521Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2521Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2521Cert : NLICert6 := mkRad2Cert L2521Lo L2521Hi L2521Cq L2521Wq

def L2521W : Fin 6 → PInt := rad2W L2521Cert

theorem L2521W_le : ∀ i, (L2521Cert.wq i).toQ ≤ (L2521W i).toQ := rad2W_le _

theorem L2521W_nonneg : ∀ i, 0 ≤ (L2521Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2521Wq i).toQ := by fin_cases i <;> norm_num [L2521Wq, QR.toQ]
  exact h

theorem L2521Shape : L2521Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2521Hlo : ∀ i, ((L2521Lo i).toQ : ℝ) ≤ ((L2521Cq i).toQ : ℝ) := by
  intro i
  have h : (L2521Lo i).toQ ≤ (L2521Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2521Hhi : ∀ i, ((L2521Cq i).toQ : ℝ) ≤ ((L2521Hi i).toQ : ℝ) := by
  intro i
  have h : (L2521Cq i).toQ ≤ (L2521Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2521Hwlo : ∀ i, ((L2521Cq i).toQ : ℝ) - ((L2521Lo i).toQ : ℝ) ≤ ((L2521Wq i).toQ : ℝ) := by
  intro i
  have h : (L2521Cq i).toQ - (L2521Lo i).toQ ≤ (L2521Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2521Hwhi : ∀ i, ((L2521Hi i).toQ : ℝ) - ((L2521Cq i).toQ : ℝ) ≤ ((L2521Wq i).toQ : ℝ) := by
  intro i
  have h : (L2521Hi i).toQ - (L2521Cq i).toQ ≤ (L2521Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2521Ctx : NLCtx L2521Cert :=
  mkCtx L2521Cert L2521Hlo L2521Hhi L2521Hwlo L2521Hwhi

/-- **The packed terminal accepts `L2521`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2521Term : pCheckTerm L2521W L2521Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2521TermPos : ∀ x ∈ L2521Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2521Ctx) L2521W_le L2521W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2521Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2521Shape pshapes_len)
    L2521Shape hpos hfoldPS L2521Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2521Bank {x : Fin 6 → ℝ} (hx : x ∈ L2521Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2521TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2522 -/

def L2522Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2522Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2522Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2522Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2522Cert : NLICert6 := mkRad2Cert L2522Lo L2522Hi L2522Cq L2522Wq

def L2522W : Fin 6 → PInt := rad2W L2522Cert

theorem L2522W_le : ∀ i, (L2522Cert.wq i).toQ ≤ (L2522W i).toQ := rad2W_le _

theorem L2522W_nonneg : ∀ i, 0 ≤ (L2522Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2522Wq i).toQ := by fin_cases i <;> norm_num [L2522Wq, QR.toQ]
  exact h

theorem L2522Shape : L2522Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2522Hlo : ∀ i, ((L2522Lo i).toQ : ℝ) ≤ ((L2522Cq i).toQ : ℝ) := by
  intro i
  have h : (L2522Lo i).toQ ≤ (L2522Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2522Hhi : ∀ i, ((L2522Cq i).toQ : ℝ) ≤ ((L2522Hi i).toQ : ℝ) := by
  intro i
  have h : (L2522Cq i).toQ ≤ (L2522Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2522Hwlo : ∀ i, ((L2522Cq i).toQ : ℝ) - ((L2522Lo i).toQ : ℝ) ≤ ((L2522Wq i).toQ : ℝ) := by
  intro i
  have h : (L2522Cq i).toQ - (L2522Lo i).toQ ≤ (L2522Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2522Hwhi : ∀ i, ((L2522Hi i).toQ : ℝ) - ((L2522Cq i).toQ : ℝ) ≤ ((L2522Wq i).toQ : ℝ) := by
  intro i
  have h : (L2522Hi i).toQ - (L2522Cq i).toQ ≤ (L2522Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2522Ctx : NLCtx L2522Cert :=
  mkCtx L2522Cert L2522Hlo L2522Hhi L2522Hwlo L2522Hwhi

/-- **The packed terminal accepts `L2522`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2522Term : pCheckTerm L2522W L2522Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2522TermPos : ∀ x ∈ L2522Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2522Ctx) L2522W_le L2522W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2522Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2522Shape pshapes_len)
    L2522Shape hpos hfoldPS L2522Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2522Bank {x : Fin 6 → ℝ} (hx : x ∈ L2522Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2522TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2523 -/

def L2523Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2523Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2523Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2523Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2523Cert : NLICert6 := mkRad2Cert L2523Lo L2523Hi L2523Cq L2523Wq

def L2523W : Fin 6 → PInt := rad2W L2523Cert

theorem L2523W_le : ∀ i, (L2523Cert.wq i).toQ ≤ (L2523W i).toQ := rad2W_le _

theorem L2523W_nonneg : ∀ i, 0 ≤ (L2523Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2523Wq i).toQ := by fin_cases i <;> norm_num [L2523Wq, QR.toQ]
  exact h

theorem L2523Shape : L2523Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2523Hlo : ∀ i, ((L2523Lo i).toQ : ℝ) ≤ ((L2523Cq i).toQ : ℝ) := by
  intro i
  have h : (L2523Lo i).toQ ≤ (L2523Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2523Hhi : ∀ i, ((L2523Cq i).toQ : ℝ) ≤ ((L2523Hi i).toQ : ℝ) := by
  intro i
  have h : (L2523Cq i).toQ ≤ (L2523Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2523Hwlo : ∀ i, ((L2523Cq i).toQ : ℝ) - ((L2523Lo i).toQ : ℝ) ≤ ((L2523Wq i).toQ : ℝ) := by
  intro i
  have h : (L2523Cq i).toQ - (L2523Lo i).toQ ≤ (L2523Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2523Hwhi : ∀ i, ((L2523Hi i).toQ : ℝ) - ((L2523Cq i).toQ : ℝ) ≤ ((L2523Wq i).toQ : ℝ) := by
  intro i
  have h : (L2523Hi i).toQ - (L2523Cq i).toQ ≤ (L2523Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2523Ctx : NLCtx L2523Cert :=
  mkCtx L2523Cert L2523Hlo L2523Hhi L2523Hwlo L2523Hwhi

/-- **The packed terminal accepts `L2523`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2523Term : pCheckTerm L2523W L2523Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2523TermPos : ∀ x ∈ L2523Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2523Ctx) L2523W_le L2523W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2523Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2523Shape pshapes_len)
    L2523Shape hpos hfoldPS L2523Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2523Bank {x : Fin 6 → ℝ} (hx : x ∈ L2523Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2523TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2524 -/

def L2524Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2524Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2524Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2524Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2524Cert : NLICert6 := mkRad2Cert L2524Lo L2524Hi L2524Cq L2524Wq

def L2524W : Fin 6 → PInt := rad2W L2524Cert

theorem L2524W_le : ∀ i, (L2524Cert.wq i).toQ ≤ (L2524W i).toQ := rad2W_le _

theorem L2524W_nonneg : ∀ i, 0 ≤ (L2524Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2524Wq i).toQ := by fin_cases i <;> norm_num [L2524Wq, QR.toQ]
  exact h

theorem L2524Shape : L2524Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2524Hlo : ∀ i, ((L2524Lo i).toQ : ℝ) ≤ ((L2524Cq i).toQ : ℝ) := by
  intro i
  have h : (L2524Lo i).toQ ≤ (L2524Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2524Hhi : ∀ i, ((L2524Cq i).toQ : ℝ) ≤ ((L2524Hi i).toQ : ℝ) := by
  intro i
  have h : (L2524Cq i).toQ ≤ (L2524Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2524Hwlo : ∀ i, ((L2524Cq i).toQ : ℝ) - ((L2524Lo i).toQ : ℝ) ≤ ((L2524Wq i).toQ : ℝ) := by
  intro i
  have h : (L2524Cq i).toQ - (L2524Lo i).toQ ≤ (L2524Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2524Hwhi : ∀ i, ((L2524Hi i).toQ : ℝ) - ((L2524Cq i).toQ : ℝ) ≤ ((L2524Wq i).toQ : ℝ) := by
  intro i
  have h : (L2524Hi i).toQ - (L2524Cq i).toQ ≤ (L2524Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2524Ctx : NLCtx L2524Cert :=
  mkCtx L2524Cert L2524Hlo L2524Hhi L2524Hwlo L2524Hwhi

/-- **The packed terminal accepts `L2524`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2524Term : pCheckTerm L2524W L2524Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2524TermPos : ∀ x ∈ L2524Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2524Ctx) L2524W_le L2524W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2524Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2524Shape pshapes_len)
    L2524Shape hpos hfoldPS L2524Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2524Bank {x : Fin 6 → ℝ} (hx : x ∈ L2524Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2524TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2525 -/

def L2525Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2525Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2525Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2525Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2525Cert : NLICert6 := mkRad2Cert L2525Lo L2525Hi L2525Cq L2525Wq

def L2525W : Fin 6 → PInt := rad2W L2525Cert

theorem L2525W_le : ∀ i, (L2525Cert.wq i).toQ ≤ (L2525W i).toQ := rad2W_le _

theorem L2525W_nonneg : ∀ i, 0 ≤ (L2525Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2525Wq i).toQ := by fin_cases i <;> norm_num [L2525Wq, QR.toQ]
  exact h

theorem L2525Shape : L2525Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2525Hlo : ∀ i, ((L2525Lo i).toQ : ℝ) ≤ ((L2525Cq i).toQ : ℝ) := by
  intro i
  have h : (L2525Lo i).toQ ≤ (L2525Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2525Hhi : ∀ i, ((L2525Cq i).toQ : ℝ) ≤ ((L2525Hi i).toQ : ℝ) := by
  intro i
  have h : (L2525Cq i).toQ ≤ (L2525Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2525Hwlo : ∀ i, ((L2525Cq i).toQ : ℝ) - ((L2525Lo i).toQ : ℝ) ≤ ((L2525Wq i).toQ : ℝ) := by
  intro i
  have h : (L2525Cq i).toQ - (L2525Lo i).toQ ≤ (L2525Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2525Hwhi : ∀ i, ((L2525Hi i).toQ : ℝ) - ((L2525Cq i).toQ : ℝ) ≤ ((L2525Wq i).toQ : ℝ) := by
  intro i
  have h : (L2525Hi i).toQ - (L2525Cq i).toQ ≤ (L2525Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2525Ctx : NLCtx L2525Cert :=
  mkCtx L2525Cert L2525Hlo L2525Hhi L2525Hwlo L2525Hwhi

/-- **The packed terminal accepts `L2525`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2525Term : pCheckTerm L2525W L2525Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2525TermPos : ∀ x ∈ L2525Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2525Ctx) L2525W_le L2525W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2525Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2525Shape pshapes_len)
    L2525Shape hpos hfoldPS L2525Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2525Bank {x : Fin 6 → ℝ} (hx : x ∈ L2525Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2525TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2526 -/

def L2526Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2526Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2526Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2526Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2526Cert : NLICert6 := mkRad2Cert L2526Lo L2526Hi L2526Cq L2526Wq

def L2526W : Fin 6 → PInt := rad2W L2526Cert

theorem L2526W_le : ∀ i, (L2526Cert.wq i).toQ ≤ (L2526W i).toQ := rad2W_le _

theorem L2526W_nonneg : ∀ i, 0 ≤ (L2526Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2526Wq i).toQ := by fin_cases i <;> norm_num [L2526Wq, QR.toQ]
  exact h

theorem L2526Shape : L2526Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2526Hlo : ∀ i, ((L2526Lo i).toQ : ℝ) ≤ ((L2526Cq i).toQ : ℝ) := by
  intro i
  have h : (L2526Lo i).toQ ≤ (L2526Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2526Hhi : ∀ i, ((L2526Cq i).toQ : ℝ) ≤ ((L2526Hi i).toQ : ℝ) := by
  intro i
  have h : (L2526Cq i).toQ ≤ (L2526Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2526Hwlo : ∀ i, ((L2526Cq i).toQ : ℝ) - ((L2526Lo i).toQ : ℝ) ≤ ((L2526Wq i).toQ : ℝ) := by
  intro i
  have h : (L2526Cq i).toQ - (L2526Lo i).toQ ≤ (L2526Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2526Hwhi : ∀ i, ((L2526Hi i).toQ : ℝ) - ((L2526Cq i).toQ : ℝ) ≤ ((L2526Wq i).toQ : ℝ) := by
  intro i
  have h : (L2526Hi i).toQ - (L2526Cq i).toQ ≤ (L2526Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2526Ctx : NLCtx L2526Cert :=
  mkCtx L2526Cert L2526Hlo L2526Hhi L2526Hwlo L2526Hwhi

/-- **The packed terminal accepts `L2526`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2526Term : pCheckTerm L2526W L2526Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2526TermPos : ∀ x ∈ L2526Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2526Ctx) L2526W_le L2526W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2526Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2526Shape pshapes_len)
    L2526Shape hpos hfoldPS L2526Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2526Bank {x : Fin 6 → ℝ} (hx : x ∈ L2526Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2526TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2527 -/

def L2527Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2527Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2527Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2527Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2527Cert : NLICert6 := mkRad2Cert L2527Lo L2527Hi L2527Cq L2527Wq

def L2527W : Fin 6 → PInt := rad2W L2527Cert

theorem L2527W_le : ∀ i, (L2527Cert.wq i).toQ ≤ (L2527W i).toQ := rad2W_le _

theorem L2527W_nonneg : ∀ i, 0 ≤ (L2527Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2527Wq i).toQ := by fin_cases i <;> norm_num [L2527Wq, QR.toQ]
  exact h

theorem L2527Shape : L2527Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2527Hlo : ∀ i, ((L2527Lo i).toQ : ℝ) ≤ ((L2527Cq i).toQ : ℝ) := by
  intro i
  have h : (L2527Lo i).toQ ≤ (L2527Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2527Hhi : ∀ i, ((L2527Cq i).toQ : ℝ) ≤ ((L2527Hi i).toQ : ℝ) := by
  intro i
  have h : (L2527Cq i).toQ ≤ (L2527Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2527Hwlo : ∀ i, ((L2527Cq i).toQ : ℝ) - ((L2527Lo i).toQ : ℝ) ≤ ((L2527Wq i).toQ : ℝ) := by
  intro i
  have h : (L2527Cq i).toQ - (L2527Lo i).toQ ≤ (L2527Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2527Hwhi : ∀ i, ((L2527Hi i).toQ : ℝ) - ((L2527Cq i).toQ : ℝ) ≤ ((L2527Wq i).toQ : ℝ) := by
  intro i
  have h : (L2527Hi i).toQ - (L2527Cq i).toQ ≤ (L2527Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2527Ctx : NLCtx L2527Cert :=
  mkCtx L2527Cert L2527Hlo L2527Hhi L2527Hwlo L2527Hwhi

/-- **The packed terminal accepts `L2527`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2527Term : pCheckTerm L2527W L2527Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2527TermPos : ∀ x ∈ L2527Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2527Ctx) L2527W_le L2527W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2527Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2527Shape pshapes_len)
    L2527Shape hpos hfoldPS L2527Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2527Bank {x : Fin 6 → ℝ} (hx : x ∈ L2527Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2527TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
