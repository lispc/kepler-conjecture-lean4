/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_023 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0368 -/

def L0368Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0368Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0368Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0368Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0368Cert : NLICert6 := mkRad2Cert L0368Lo L0368Hi L0368Cq L0368Wq

def L0368W : Fin 6 → PInt := rad2W L0368Cert

theorem L0368W_le : ∀ i, (L0368Cert.wq i).toQ ≤ (L0368W i).toQ := rad2W_le _

theorem L0368W_nonneg : ∀ i, 0 ≤ (L0368Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0368Wq i).toQ := by fin_cases i <;> norm_num [L0368Wq, QR.toQ]
  exact h

theorem L0368Shape : L0368Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0368Hlo : ∀ i, ((L0368Lo i).toQ : ℝ) ≤ ((L0368Cq i).toQ : ℝ) := by
  intro i
  have h : (L0368Lo i).toQ ≤ (L0368Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0368Hhi : ∀ i, ((L0368Cq i).toQ : ℝ) ≤ ((L0368Hi i).toQ : ℝ) := by
  intro i
  have h : (L0368Cq i).toQ ≤ (L0368Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0368Hwlo : ∀ i, ((L0368Cq i).toQ : ℝ) - ((L0368Lo i).toQ : ℝ) ≤ ((L0368Wq i).toQ : ℝ) := by
  intro i
  have h : (L0368Cq i).toQ - (L0368Lo i).toQ ≤ (L0368Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0368Hwhi : ∀ i, ((L0368Hi i).toQ : ℝ) - ((L0368Cq i).toQ : ℝ) ≤ ((L0368Wq i).toQ : ℝ) := by
  intro i
  have h : (L0368Hi i).toQ - (L0368Cq i).toQ ≤ (L0368Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0368Ctx : NLCtx L0368Cert :=
  mkCtx L0368Cert L0368Hlo L0368Hhi L0368Hwlo L0368Hwhi

/-- **The packed terminal accepts `L0368`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0368Term : pCheckTerm L0368W L0368Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0368TermPos : ∀ x ∈ L0368Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0368Ctx) L0368W_le L0368W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0368Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0368Shape pshapes_len)
    L0368Shape hpos hfoldPS L0368Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0368Bank {x : Fin 6 → ℝ} (hx : x ∈ L0368Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0368TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0369 -/

def L0369Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0369Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0369Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0369Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0369Cert : NLICert6 := mkRad2Cert L0369Lo L0369Hi L0369Cq L0369Wq

def L0369W : Fin 6 → PInt := rad2W L0369Cert

theorem L0369W_le : ∀ i, (L0369Cert.wq i).toQ ≤ (L0369W i).toQ := rad2W_le _

theorem L0369W_nonneg : ∀ i, 0 ≤ (L0369Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0369Wq i).toQ := by fin_cases i <;> norm_num [L0369Wq, QR.toQ]
  exact h

theorem L0369Shape : L0369Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0369Hlo : ∀ i, ((L0369Lo i).toQ : ℝ) ≤ ((L0369Cq i).toQ : ℝ) := by
  intro i
  have h : (L0369Lo i).toQ ≤ (L0369Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0369Hhi : ∀ i, ((L0369Cq i).toQ : ℝ) ≤ ((L0369Hi i).toQ : ℝ) := by
  intro i
  have h : (L0369Cq i).toQ ≤ (L0369Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0369Hwlo : ∀ i, ((L0369Cq i).toQ : ℝ) - ((L0369Lo i).toQ : ℝ) ≤ ((L0369Wq i).toQ : ℝ) := by
  intro i
  have h : (L0369Cq i).toQ - (L0369Lo i).toQ ≤ (L0369Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0369Hwhi : ∀ i, ((L0369Hi i).toQ : ℝ) - ((L0369Cq i).toQ : ℝ) ≤ ((L0369Wq i).toQ : ℝ) := by
  intro i
  have h : (L0369Hi i).toQ - (L0369Cq i).toQ ≤ (L0369Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0369Ctx : NLCtx L0369Cert :=
  mkCtx L0369Cert L0369Hlo L0369Hhi L0369Hwlo L0369Hwhi

/-- **The packed terminal accepts `L0369`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0369Term : pCheckTerm L0369W L0369Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0369TermPos : ∀ x ∈ L0369Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0369Ctx) L0369W_le L0369W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0369Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0369Shape pshapes_len)
    L0369Shape hpos hfoldPS L0369Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0369Bank {x : Fin 6 → ℝ} (hx : x ∈ L0369Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0369TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0370 -/

def L0370Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0370Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0370Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0370Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0370Cert : NLICert6 := mkRad2Cert L0370Lo L0370Hi L0370Cq L0370Wq

def L0370W : Fin 6 → PInt := rad2W L0370Cert

theorem L0370W_le : ∀ i, (L0370Cert.wq i).toQ ≤ (L0370W i).toQ := rad2W_le _

theorem L0370W_nonneg : ∀ i, 0 ≤ (L0370Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0370Wq i).toQ := by fin_cases i <;> norm_num [L0370Wq, QR.toQ]
  exact h

theorem L0370Shape : L0370Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0370Hlo : ∀ i, ((L0370Lo i).toQ : ℝ) ≤ ((L0370Cq i).toQ : ℝ) := by
  intro i
  have h : (L0370Lo i).toQ ≤ (L0370Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0370Hhi : ∀ i, ((L0370Cq i).toQ : ℝ) ≤ ((L0370Hi i).toQ : ℝ) := by
  intro i
  have h : (L0370Cq i).toQ ≤ (L0370Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0370Hwlo : ∀ i, ((L0370Cq i).toQ : ℝ) - ((L0370Lo i).toQ : ℝ) ≤ ((L0370Wq i).toQ : ℝ) := by
  intro i
  have h : (L0370Cq i).toQ - (L0370Lo i).toQ ≤ (L0370Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0370Hwhi : ∀ i, ((L0370Hi i).toQ : ℝ) - ((L0370Cq i).toQ : ℝ) ≤ ((L0370Wq i).toQ : ℝ) := by
  intro i
  have h : (L0370Hi i).toQ - (L0370Cq i).toQ ≤ (L0370Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0370Ctx : NLCtx L0370Cert :=
  mkCtx L0370Cert L0370Hlo L0370Hhi L0370Hwlo L0370Hwhi

/-- **The packed terminal accepts `L0370`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0370Term : pCheckTerm L0370W L0370Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0370TermPos : ∀ x ∈ L0370Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0370Ctx) L0370W_le L0370W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0370Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0370Shape pshapes_len)
    L0370Shape hpos hfoldPS L0370Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0370Bank {x : Fin 6 → ℝ} (hx : x ∈ L0370Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0370TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0371 -/

def L0371Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0371Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0371Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0371Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0371Cert : NLICert6 := mkRad2Cert L0371Lo L0371Hi L0371Cq L0371Wq

def L0371W : Fin 6 → PInt := rad2W L0371Cert

theorem L0371W_le : ∀ i, (L0371Cert.wq i).toQ ≤ (L0371W i).toQ := rad2W_le _

theorem L0371W_nonneg : ∀ i, 0 ≤ (L0371Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0371Wq i).toQ := by fin_cases i <;> norm_num [L0371Wq, QR.toQ]
  exact h

theorem L0371Shape : L0371Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0371Hlo : ∀ i, ((L0371Lo i).toQ : ℝ) ≤ ((L0371Cq i).toQ : ℝ) := by
  intro i
  have h : (L0371Lo i).toQ ≤ (L0371Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0371Hhi : ∀ i, ((L0371Cq i).toQ : ℝ) ≤ ((L0371Hi i).toQ : ℝ) := by
  intro i
  have h : (L0371Cq i).toQ ≤ (L0371Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0371Hwlo : ∀ i, ((L0371Cq i).toQ : ℝ) - ((L0371Lo i).toQ : ℝ) ≤ ((L0371Wq i).toQ : ℝ) := by
  intro i
  have h : (L0371Cq i).toQ - (L0371Lo i).toQ ≤ (L0371Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0371Hwhi : ∀ i, ((L0371Hi i).toQ : ℝ) - ((L0371Cq i).toQ : ℝ) ≤ ((L0371Wq i).toQ : ℝ) := by
  intro i
  have h : (L0371Hi i).toQ - (L0371Cq i).toQ ≤ (L0371Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0371Ctx : NLCtx L0371Cert :=
  mkCtx L0371Cert L0371Hlo L0371Hhi L0371Hwlo L0371Hwhi

/-- **The packed terminal accepts `L0371`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0371Term : pCheckTerm L0371W L0371Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0371TermPos : ∀ x ∈ L0371Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0371Ctx) L0371W_le L0371W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0371Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0371Shape pshapes_len)
    L0371Shape hpos hfoldPS L0371Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0371Bank {x : Fin 6 → ℝ} (hx : x ∈ L0371Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0371TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0372 -/

def L0372Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0372Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0372Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0372Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0372Cert : NLICert6 := mkRad2Cert L0372Lo L0372Hi L0372Cq L0372Wq

def L0372W : Fin 6 → PInt := rad2W L0372Cert

theorem L0372W_le : ∀ i, (L0372Cert.wq i).toQ ≤ (L0372W i).toQ := rad2W_le _

theorem L0372W_nonneg : ∀ i, 0 ≤ (L0372Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0372Wq i).toQ := by fin_cases i <;> norm_num [L0372Wq, QR.toQ]
  exact h

theorem L0372Shape : L0372Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0372Hlo : ∀ i, ((L0372Lo i).toQ : ℝ) ≤ ((L0372Cq i).toQ : ℝ) := by
  intro i
  have h : (L0372Lo i).toQ ≤ (L0372Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0372Hhi : ∀ i, ((L0372Cq i).toQ : ℝ) ≤ ((L0372Hi i).toQ : ℝ) := by
  intro i
  have h : (L0372Cq i).toQ ≤ (L0372Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0372Hwlo : ∀ i, ((L0372Cq i).toQ : ℝ) - ((L0372Lo i).toQ : ℝ) ≤ ((L0372Wq i).toQ : ℝ) := by
  intro i
  have h : (L0372Cq i).toQ - (L0372Lo i).toQ ≤ (L0372Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0372Hwhi : ∀ i, ((L0372Hi i).toQ : ℝ) - ((L0372Cq i).toQ : ℝ) ≤ ((L0372Wq i).toQ : ℝ) := by
  intro i
  have h : (L0372Hi i).toQ - (L0372Cq i).toQ ≤ (L0372Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0372Ctx : NLCtx L0372Cert :=
  mkCtx L0372Cert L0372Hlo L0372Hhi L0372Hwlo L0372Hwhi

/-- **The packed terminal accepts `L0372`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0372Term : pCheckTerm L0372W L0372Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0372TermPos : ∀ x ∈ L0372Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0372Ctx) L0372W_le L0372W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0372Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0372Shape pshapes_len)
    L0372Shape hpos hfoldPS L0372Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0372Bank {x : Fin 6 → ℝ} (hx : x ∈ L0372Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0372TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0373 -/

def L0373Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0373Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0373Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0373Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0373Cert : NLICert6 := mkRad2Cert L0373Lo L0373Hi L0373Cq L0373Wq

def L0373W : Fin 6 → PInt := rad2W L0373Cert

theorem L0373W_le : ∀ i, (L0373Cert.wq i).toQ ≤ (L0373W i).toQ := rad2W_le _

theorem L0373W_nonneg : ∀ i, 0 ≤ (L0373Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0373Wq i).toQ := by fin_cases i <;> norm_num [L0373Wq, QR.toQ]
  exact h

theorem L0373Shape : L0373Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0373Hlo : ∀ i, ((L0373Lo i).toQ : ℝ) ≤ ((L0373Cq i).toQ : ℝ) := by
  intro i
  have h : (L0373Lo i).toQ ≤ (L0373Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0373Hhi : ∀ i, ((L0373Cq i).toQ : ℝ) ≤ ((L0373Hi i).toQ : ℝ) := by
  intro i
  have h : (L0373Cq i).toQ ≤ (L0373Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0373Hwlo : ∀ i, ((L0373Cq i).toQ : ℝ) - ((L0373Lo i).toQ : ℝ) ≤ ((L0373Wq i).toQ : ℝ) := by
  intro i
  have h : (L0373Cq i).toQ - (L0373Lo i).toQ ≤ (L0373Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0373Hwhi : ∀ i, ((L0373Hi i).toQ : ℝ) - ((L0373Cq i).toQ : ℝ) ≤ ((L0373Wq i).toQ : ℝ) := by
  intro i
  have h : (L0373Hi i).toQ - (L0373Cq i).toQ ≤ (L0373Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0373Ctx : NLCtx L0373Cert :=
  mkCtx L0373Cert L0373Hlo L0373Hhi L0373Hwlo L0373Hwhi

/-- **The packed terminal accepts `L0373`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0373Term : pCheckTerm L0373W L0373Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0373TermPos : ∀ x ∈ L0373Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0373Ctx) L0373W_le L0373W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0373Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0373Shape pshapes_len)
    L0373Shape hpos hfoldPS L0373Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0373Bank {x : Fin 6 → ℝ} (hx : x ∈ L0373Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0373TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0374 -/

def L0374Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0374Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0374Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0374Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0374Cert : NLICert6 := mkRad2Cert L0374Lo L0374Hi L0374Cq L0374Wq

def L0374W : Fin 6 → PInt := rad2W L0374Cert

theorem L0374W_le : ∀ i, (L0374Cert.wq i).toQ ≤ (L0374W i).toQ := rad2W_le _

theorem L0374W_nonneg : ∀ i, 0 ≤ (L0374Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0374Wq i).toQ := by fin_cases i <;> norm_num [L0374Wq, QR.toQ]
  exact h

theorem L0374Shape : L0374Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0374Hlo : ∀ i, ((L0374Lo i).toQ : ℝ) ≤ ((L0374Cq i).toQ : ℝ) := by
  intro i
  have h : (L0374Lo i).toQ ≤ (L0374Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0374Hhi : ∀ i, ((L0374Cq i).toQ : ℝ) ≤ ((L0374Hi i).toQ : ℝ) := by
  intro i
  have h : (L0374Cq i).toQ ≤ (L0374Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0374Hwlo : ∀ i, ((L0374Cq i).toQ : ℝ) - ((L0374Lo i).toQ : ℝ) ≤ ((L0374Wq i).toQ : ℝ) := by
  intro i
  have h : (L0374Cq i).toQ - (L0374Lo i).toQ ≤ (L0374Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0374Hwhi : ∀ i, ((L0374Hi i).toQ : ℝ) - ((L0374Cq i).toQ : ℝ) ≤ ((L0374Wq i).toQ : ℝ) := by
  intro i
  have h : (L0374Hi i).toQ - (L0374Cq i).toQ ≤ (L0374Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0374Ctx : NLCtx L0374Cert :=
  mkCtx L0374Cert L0374Hlo L0374Hhi L0374Hwlo L0374Hwhi

/-- **The packed terminal accepts `L0374`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0374Term : pCheckTerm L0374W L0374Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0374TermPos : ∀ x ∈ L0374Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0374Ctx) L0374W_le L0374W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0374Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0374Shape pshapes_len)
    L0374Shape hpos hfoldPS L0374Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0374Bank {x : Fin 6 → ℝ} (hx : x ∈ L0374Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0374TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0375 -/

def L0375Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0375Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0375Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0375Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0375Cert : NLICert6 := mkRad2Cert L0375Lo L0375Hi L0375Cq L0375Wq

def L0375W : Fin 6 → PInt := rad2W L0375Cert

theorem L0375W_le : ∀ i, (L0375Cert.wq i).toQ ≤ (L0375W i).toQ := rad2W_le _

theorem L0375W_nonneg : ∀ i, 0 ≤ (L0375Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0375Wq i).toQ := by fin_cases i <;> norm_num [L0375Wq, QR.toQ]
  exact h

theorem L0375Shape : L0375Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0375Hlo : ∀ i, ((L0375Lo i).toQ : ℝ) ≤ ((L0375Cq i).toQ : ℝ) := by
  intro i
  have h : (L0375Lo i).toQ ≤ (L0375Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0375Hhi : ∀ i, ((L0375Cq i).toQ : ℝ) ≤ ((L0375Hi i).toQ : ℝ) := by
  intro i
  have h : (L0375Cq i).toQ ≤ (L0375Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0375Hwlo : ∀ i, ((L0375Cq i).toQ : ℝ) - ((L0375Lo i).toQ : ℝ) ≤ ((L0375Wq i).toQ : ℝ) := by
  intro i
  have h : (L0375Cq i).toQ - (L0375Lo i).toQ ≤ (L0375Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0375Hwhi : ∀ i, ((L0375Hi i).toQ : ℝ) - ((L0375Cq i).toQ : ℝ) ≤ ((L0375Wq i).toQ : ℝ) := by
  intro i
  have h : (L0375Hi i).toQ - (L0375Cq i).toQ ≤ (L0375Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0375Ctx : NLCtx L0375Cert :=
  mkCtx L0375Cert L0375Hlo L0375Hhi L0375Hwlo L0375Hwhi

/-- **The packed terminal accepts `L0375`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0375Term : pCheckTerm L0375W L0375Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0375TermPos : ∀ x ∈ L0375Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0375Ctx) L0375W_le L0375W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0375Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0375Shape pshapes_len)
    L0375Shape hpos hfoldPS L0375Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0375Bank {x : Fin 6 → ℝ} (hx : x ∈ L0375Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0375TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0376 -/

def L0376Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0376Hi : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0376Cq : Fin 6 → QR := ![⟨(411017 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0376Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0376Cert : NLICert6 := mkRad2Cert L0376Lo L0376Hi L0376Cq L0376Wq

def L0376W : Fin 6 → PInt := rad2W L0376Cert

theorem L0376W_le : ∀ i, (L0376Cert.wq i).toQ ≤ (L0376W i).toQ := rad2W_le _

theorem L0376W_nonneg : ∀ i, 0 ≤ (L0376Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0376Wq i).toQ := by fin_cases i <;> norm_num [L0376Wq, QR.toQ]
  exact h

theorem L0376Shape : L0376Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0376Hlo : ∀ i, ((L0376Lo i).toQ : ℝ) ≤ ((L0376Cq i).toQ : ℝ) := by
  intro i
  have h : (L0376Lo i).toQ ≤ (L0376Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0376Hhi : ∀ i, ((L0376Cq i).toQ : ℝ) ≤ ((L0376Hi i).toQ : ℝ) := by
  intro i
  have h : (L0376Cq i).toQ ≤ (L0376Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0376Hwlo : ∀ i, ((L0376Cq i).toQ : ℝ) - ((L0376Lo i).toQ : ℝ) ≤ ((L0376Wq i).toQ : ℝ) := by
  intro i
  have h : (L0376Cq i).toQ - (L0376Lo i).toQ ≤ (L0376Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0376Hwhi : ∀ i, ((L0376Hi i).toQ : ℝ) - ((L0376Cq i).toQ : ℝ) ≤ ((L0376Wq i).toQ : ℝ) := by
  intro i
  have h : (L0376Hi i).toQ - (L0376Cq i).toQ ≤ (L0376Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0376Ctx : NLCtx L0376Cert :=
  mkCtx L0376Cert L0376Hlo L0376Hhi L0376Hwlo L0376Hwhi

/-- **The packed terminal accepts `L0376`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0376Term : pCheckTerm L0376W L0376Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0376TermPos : ∀ x ∈ L0376Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0376Ctx) L0376W_le L0376W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0376Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0376Shape pshapes_len)
    L0376Shape hpos hfoldPS L0376Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0376Bank {x : Fin 6 → ℝ} (hx : x ∈ L0376Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0376TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0377 -/

def L0377Lo : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0377Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0377Cq : Fin 6 → QR := ![⟨(414763 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0377Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0377Cert : NLICert6 := mkRad2Cert L0377Lo L0377Hi L0377Cq L0377Wq

def L0377W : Fin 6 → PInt := rad2W L0377Cert

theorem L0377W_le : ∀ i, (L0377Cert.wq i).toQ ≤ (L0377W i).toQ := rad2W_le _

theorem L0377W_nonneg : ∀ i, 0 ≤ (L0377Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0377Wq i).toQ := by fin_cases i <;> norm_num [L0377Wq, QR.toQ]
  exact h

theorem L0377Shape : L0377Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0377Hlo : ∀ i, ((L0377Lo i).toQ : ℝ) ≤ ((L0377Cq i).toQ : ℝ) := by
  intro i
  have h : (L0377Lo i).toQ ≤ (L0377Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0377Hhi : ∀ i, ((L0377Cq i).toQ : ℝ) ≤ ((L0377Hi i).toQ : ℝ) := by
  intro i
  have h : (L0377Cq i).toQ ≤ (L0377Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0377Hwlo : ∀ i, ((L0377Cq i).toQ : ℝ) - ((L0377Lo i).toQ : ℝ) ≤ ((L0377Wq i).toQ : ℝ) := by
  intro i
  have h : (L0377Cq i).toQ - (L0377Lo i).toQ ≤ (L0377Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0377Hwhi : ∀ i, ((L0377Hi i).toQ : ℝ) - ((L0377Cq i).toQ : ℝ) ≤ ((L0377Wq i).toQ : ℝ) := by
  intro i
  have h : (L0377Hi i).toQ - (L0377Cq i).toQ ≤ (L0377Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0377Ctx : NLCtx L0377Cert :=
  mkCtx L0377Cert L0377Hlo L0377Hhi L0377Hwlo L0377Hwhi

/-- **The packed terminal accepts `L0377`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0377Term : pCheckTerm L0377W L0377Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0377TermPos : ∀ x ∈ L0377Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0377Ctx) L0377W_le L0377W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0377Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0377Shape pshapes_len)
    L0377Shape hpos hfoldPS L0377Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0377Bank {x : Fin 6 → ℝ} (hx : x ∈ L0377Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0377TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0378 -/

def L0378Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0378Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0378Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0378Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0378Cert : NLICert6 := mkRad2Cert L0378Lo L0378Hi L0378Cq L0378Wq

def L0378W : Fin 6 → PInt := rad2W L0378Cert

theorem L0378W_le : ∀ i, (L0378Cert.wq i).toQ ≤ (L0378W i).toQ := rad2W_le _

theorem L0378W_nonneg : ∀ i, 0 ≤ (L0378Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0378Wq i).toQ := by fin_cases i <;> norm_num [L0378Wq, QR.toQ]
  exact h

theorem L0378Shape : L0378Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0378Hlo : ∀ i, ((L0378Lo i).toQ : ℝ) ≤ ((L0378Cq i).toQ : ℝ) := by
  intro i
  have h : (L0378Lo i).toQ ≤ (L0378Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0378Hhi : ∀ i, ((L0378Cq i).toQ : ℝ) ≤ ((L0378Hi i).toQ : ℝ) := by
  intro i
  have h : (L0378Cq i).toQ ≤ (L0378Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0378Hwlo : ∀ i, ((L0378Cq i).toQ : ℝ) - ((L0378Lo i).toQ : ℝ) ≤ ((L0378Wq i).toQ : ℝ) := by
  intro i
  have h : (L0378Cq i).toQ - (L0378Lo i).toQ ≤ (L0378Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0378Hwhi : ∀ i, ((L0378Hi i).toQ : ℝ) - ((L0378Cq i).toQ : ℝ) ≤ ((L0378Wq i).toQ : ℝ) := by
  intro i
  have h : (L0378Hi i).toQ - (L0378Cq i).toQ ≤ (L0378Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0378Ctx : NLCtx L0378Cert :=
  mkCtx L0378Cert L0378Hlo L0378Hhi L0378Hwlo L0378Hwhi

/-- **The packed terminal accepts `L0378`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0378Term : pCheckTerm L0378W L0378Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0378TermPos : ∀ x ∈ L0378Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0378Ctx) L0378W_le L0378W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0378Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0378Shape pshapes_len)
    L0378Shape hpos hfoldPS L0378Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0378Bank {x : Fin 6 → ℝ} (hx : x ∈ L0378Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0378TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0379 -/

def L0379Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0379Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(52897 : Int), 24999⟩]
def L0379Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(420279 : Int), 199999⟩]
def L0379Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0379Cert : NLICert6 := mkRad2Cert L0379Lo L0379Hi L0379Cq L0379Wq

def L0379W : Fin 6 → PInt := rad2W L0379Cert

theorem L0379W_le : ∀ i, (L0379Cert.wq i).toQ ≤ (L0379W i).toQ := rad2W_le _

theorem L0379W_nonneg : ∀ i, 0 ≤ (L0379Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0379Wq i).toQ := by fin_cases i <;> norm_num [L0379Wq, QR.toQ]
  exact h

theorem L0379Shape : L0379Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0379Hlo : ∀ i, ((L0379Lo i).toQ : ℝ) ≤ ((L0379Cq i).toQ : ℝ) := by
  intro i
  have h : (L0379Lo i).toQ ≤ (L0379Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0379Hhi : ∀ i, ((L0379Cq i).toQ : ℝ) ≤ ((L0379Hi i).toQ : ℝ) := by
  intro i
  have h : (L0379Cq i).toQ ≤ (L0379Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0379Hwlo : ∀ i, ((L0379Cq i).toQ : ℝ) - ((L0379Lo i).toQ : ℝ) ≤ ((L0379Wq i).toQ : ℝ) := by
  intro i
  have h : (L0379Cq i).toQ - (L0379Lo i).toQ ≤ (L0379Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0379Hwhi : ∀ i, ((L0379Hi i).toQ : ℝ) - ((L0379Cq i).toQ : ℝ) ≤ ((L0379Wq i).toQ : ℝ) := by
  intro i
  have h : (L0379Hi i).toQ - (L0379Cq i).toQ ≤ (L0379Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0379Ctx : NLCtx L0379Cert :=
  mkCtx L0379Cert L0379Hlo L0379Hhi L0379Hwlo L0379Hwhi

/-- **The packed terminal accepts `L0379`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0379Term : pCheckTerm L0379W L0379Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0379TermPos : ∀ x ∈ L0379Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0379Ctx) L0379W_le L0379W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0379Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0379Shape pshapes_len)
    L0379Shape hpos hfoldPS L0379Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0379Bank {x : Fin 6 → ℝ} (hx : x ∈ L0379Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0379TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0380 -/

def L0380Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0380Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0380Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(420279 : Int), 199999⟩]
def L0380Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0380Cert : NLICert6 := mkRad2Cert L0380Lo L0380Hi L0380Cq L0380Wq

def L0380W : Fin 6 → PInt := rad2W L0380Cert

theorem L0380W_le : ∀ i, (L0380Cert.wq i).toQ ≤ (L0380W i).toQ := rad2W_le _

theorem L0380W_nonneg : ∀ i, 0 ≤ (L0380Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0380Wq i).toQ := by fin_cases i <;> norm_num [L0380Wq, QR.toQ]
  exact h

theorem L0380Shape : L0380Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0380Hlo : ∀ i, ((L0380Lo i).toQ : ℝ) ≤ ((L0380Cq i).toQ : ℝ) := by
  intro i
  have h : (L0380Lo i).toQ ≤ (L0380Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0380Hhi : ∀ i, ((L0380Cq i).toQ : ℝ) ≤ ((L0380Hi i).toQ : ℝ) := by
  intro i
  have h : (L0380Cq i).toQ ≤ (L0380Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0380Hwlo : ∀ i, ((L0380Cq i).toQ : ℝ) - ((L0380Lo i).toQ : ℝ) ≤ ((L0380Wq i).toQ : ℝ) := by
  intro i
  have h : (L0380Cq i).toQ - (L0380Lo i).toQ ≤ (L0380Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0380Hwhi : ∀ i, ((L0380Hi i).toQ : ℝ) - ((L0380Cq i).toQ : ℝ) ≤ ((L0380Wq i).toQ : ℝ) := by
  intro i
  have h : (L0380Hi i).toQ - (L0380Cq i).toQ ≤ (L0380Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0380Ctx : NLCtx L0380Cert :=
  mkCtx L0380Cert L0380Hlo L0380Hhi L0380Hwlo L0380Hwhi

/-- **The packed terminal accepts `L0380`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0380Term : pCheckTerm L0380W L0380Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0380TermPos : ∀ x ∈ L0380Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0380Ctx) L0380W_le L0380W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0380Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0380Shape pshapes_len)
    L0380Shape hpos hfoldPS L0380Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0380Bank {x : Fin 6 → ℝ} (hx : x ∈ L0380Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0380TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0381 -/

def L0381Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0381Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0381Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0381Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0381Cert : NLICert6 := mkRad2Cert L0381Lo L0381Hi L0381Cq L0381Wq

def L0381W : Fin 6 → PInt := rad2W L0381Cert

theorem L0381W_le : ∀ i, (L0381Cert.wq i).toQ ≤ (L0381W i).toQ := rad2W_le _

theorem L0381W_nonneg : ∀ i, 0 ≤ (L0381Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0381Wq i).toQ := by fin_cases i <;> norm_num [L0381Wq, QR.toQ]
  exact h

theorem L0381Shape : L0381Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0381Hlo : ∀ i, ((L0381Lo i).toQ : ℝ) ≤ ((L0381Cq i).toQ : ℝ) := by
  intro i
  have h : (L0381Lo i).toQ ≤ (L0381Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0381Hhi : ∀ i, ((L0381Cq i).toQ : ℝ) ≤ ((L0381Hi i).toQ : ℝ) := by
  intro i
  have h : (L0381Cq i).toQ ≤ (L0381Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0381Hwlo : ∀ i, ((L0381Cq i).toQ : ℝ) - ((L0381Lo i).toQ : ℝ) ≤ ((L0381Wq i).toQ : ℝ) := by
  intro i
  have h : (L0381Cq i).toQ - (L0381Lo i).toQ ≤ (L0381Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0381Hwhi : ∀ i, ((L0381Hi i).toQ : ℝ) - ((L0381Cq i).toQ : ℝ) ≤ ((L0381Wq i).toQ : ℝ) := by
  intro i
  have h : (L0381Hi i).toQ - (L0381Cq i).toQ ≤ (L0381Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0381Ctx : NLCtx L0381Cert :=
  mkCtx L0381Cert L0381Hlo L0381Hhi L0381Hwlo L0381Hwhi

/-- **The packed terminal accepts `L0381`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0381Term : pCheckTerm L0381W L0381Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0381TermPos : ∀ x ∈ L0381Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0381Ctx) L0381W_le L0381W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0381Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0381Shape pshapes_len)
    L0381Shape hpos hfoldPS L0381Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0381Bank {x : Fin 6 → ℝ} (hx : x ∈ L0381Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0381TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0382 -/

def L0382Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0382Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0382Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0382Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0382Cert : NLICert6 := mkRad2Cert L0382Lo L0382Hi L0382Cq L0382Wq

def L0382W : Fin 6 → PInt := rad2W L0382Cert

theorem L0382W_le : ∀ i, (L0382Cert.wq i).toQ ≤ (L0382W i).toQ := rad2W_le _

theorem L0382W_nonneg : ∀ i, 0 ≤ (L0382Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0382Wq i).toQ := by fin_cases i <;> norm_num [L0382Wq, QR.toQ]
  exact h

theorem L0382Shape : L0382Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0382Hlo : ∀ i, ((L0382Lo i).toQ : ℝ) ≤ ((L0382Cq i).toQ : ℝ) := by
  intro i
  have h : (L0382Lo i).toQ ≤ (L0382Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0382Hhi : ∀ i, ((L0382Cq i).toQ : ℝ) ≤ ((L0382Hi i).toQ : ℝ) := by
  intro i
  have h : (L0382Cq i).toQ ≤ (L0382Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0382Hwlo : ∀ i, ((L0382Cq i).toQ : ℝ) - ((L0382Lo i).toQ : ℝ) ≤ ((L0382Wq i).toQ : ℝ) := by
  intro i
  have h : (L0382Cq i).toQ - (L0382Lo i).toQ ≤ (L0382Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0382Hwhi : ∀ i, ((L0382Hi i).toQ : ℝ) - ((L0382Cq i).toQ : ℝ) ≤ ((L0382Wq i).toQ : ℝ) := by
  intro i
  have h : (L0382Hi i).toQ - (L0382Cq i).toQ ≤ (L0382Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0382Ctx : NLCtx L0382Cert :=
  mkCtx L0382Cert L0382Hlo L0382Hhi L0382Hwlo L0382Hwhi

/-- **The packed terminal accepts `L0382`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0382Term : pCheckTerm L0382W L0382Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0382TermPos : ∀ x ∈ L0382Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0382Ctx) L0382W_le L0382W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0382Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0382Shape pshapes_len)
    L0382Shape hpos hfoldPS L0382Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0382Bank {x : Fin 6 → ℝ} (hx : x ∈ L0382Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0382TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0383 -/

def L0383Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0383Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0383Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0383Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0383Cert : NLICert6 := mkRad2Cert L0383Lo L0383Hi L0383Cq L0383Wq

def L0383W : Fin 6 → PInt := rad2W L0383Cert

theorem L0383W_le : ∀ i, (L0383Cert.wq i).toQ ≤ (L0383W i).toQ := rad2W_le _

theorem L0383W_nonneg : ∀ i, 0 ≤ (L0383Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0383Wq i).toQ := by fin_cases i <;> norm_num [L0383Wq, QR.toQ]
  exact h

theorem L0383Shape : L0383Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0383Hlo : ∀ i, ((L0383Lo i).toQ : ℝ) ≤ ((L0383Cq i).toQ : ℝ) := by
  intro i
  have h : (L0383Lo i).toQ ≤ (L0383Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0383Hhi : ∀ i, ((L0383Cq i).toQ : ℝ) ≤ ((L0383Hi i).toQ : ℝ) := by
  intro i
  have h : (L0383Cq i).toQ ≤ (L0383Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0383Hwlo : ∀ i, ((L0383Cq i).toQ : ℝ) - ((L0383Lo i).toQ : ℝ) ≤ ((L0383Wq i).toQ : ℝ) := by
  intro i
  have h : (L0383Cq i).toQ - (L0383Lo i).toQ ≤ (L0383Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0383Hwhi : ∀ i, ((L0383Hi i).toQ : ℝ) - ((L0383Cq i).toQ : ℝ) ≤ ((L0383Wq i).toQ : ℝ) := by
  intro i
  have h : (L0383Hi i).toQ - (L0383Cq i).toQ ≤ (L0383Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0383Ctx : NLCtx L0383Cert :=
  mkCtx L0383Cert L0383Hlo L0383Hhi L0383Hwlo L0383Hwhi

/-- **The packed terminal accepts `L0383`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0383Term : pCheckTerm L0383W L0383Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0383TermPos : ∀ x ∈ L0383Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0383Ctx) L0383W_le L0383W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0383Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0383Shape pshapes_len)
    L0383Shape hpos hfoldPS L0383Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0383Bank {x : Fin 6 → ℝ} (hx : x ∈ L0383Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0383TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
