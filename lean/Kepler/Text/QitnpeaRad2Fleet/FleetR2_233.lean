/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_233 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3728 -/

def L3728Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3728Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3728Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3728Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3728Cert : NLICert6 := mkRad2Cert L3728Lo L3728Hi L3728Cq L3728Wq

def L3728W : Fin 6 → PInt := rad2W L3728Cert

theorem L3728W_le : ∀ i, (L3728Cert.wq i).toQ ≤ (L3728W i).toQ := rad2W_le _

theorem L3728W_nonneg : ∀ i, 0 ≤ (L3728Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3728Wq i).toQ := by fin_cases i <;> norm_num [L3728Wq, QR.toQ]
  exact h

theorem L3728Shape : L3728Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3728Hlo : ∀ i, ((L3728Lo i).toQ : ℝ) ≤ ((L3728Cq i).toQ : ℝ) := by
  intro i
  have h : (L3728Lo i).toQ ≤ (L3728Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3728Hhi : ∀ i, ((L3728Cq i).toQ : ℝ) ≤ ((L3728Hi i).toQ : ℝ) := by
  intro i
  have h : (L3728Cq i).toQ ≤ (L3728Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3728Hwlo : ∀ i, ((L3728Cq i).toQ : ℝ) - ((L3728Lo i).toQ : ℝ) ≤ ((L3728Wq i).toQ : ℝ) := by
  intro i
  have h : (L3728Cq i).toQ - (L3728Lo i).toQ ≤ (L3728Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3728Hwhi : ∀ i, ((L3728Hi i).toQ : ℝ) - ((L3728Cq i).toQ : ℝ) ≤ ((L3728Wq i).toQ : ℝ) := by
  intro i
  have h : (L3728Hi i).toQ - (L3728Cq i).toQ ≤ (L3728Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3728Ctx : NLCtx L3728Cert :=
  mkCtx L3728Cert L3728Hlo L3728Hhi L3728Hwlo L3728Hwhi

/-- **The packed terminal accepts `L3728`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3728Term : pCheckTerm L3728W L3728Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3728TermPos : ∀ x ∈ L3728Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3728Ctx) L3728W_le L3728W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3728Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3728Shape pshapes_len)
    L3728Shape hpos hfoldPS L3728Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3728Bank {x : Fin 6 → ℝ} (hx : x ∈ L3728Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3728TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3729 -/

def L3729Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3729Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3729Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3729Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3729Cert : NLICert6 := mkRad2Cert L3729Lo L3729Hi L3729Cq L3729Wq

def L3729W : Fin 6 → PInt := rad2W L3729Cert

theorem L3729W_le : ∀ i, (L3729Cert.wq i).toQ ≤ (L3729W i).toQ := rad2W_le _

theorem L3729W_nonneg : ∀ i, 0 ≤ (L3729Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3729Wq i).toQ := by fin_cases i <;> norm_num [L3729Wq, QR.toQ]
  exact h

theorem L3729Shape : L3729Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3729Hlo : ∀ i, ((L3729Lo i).toQ : ℝ) ≤ ((L3729Cq i).toQ : ℝ) := by
  intro i
  have h : (L3729Lo i).toQ ≤ (L3729Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3729Hhi : ∀ i, ((L3729Cq i).toQ : ℝ) ≤ ((L3729Hi i).toQ : ℝ) := by
  intro i
  have h : (L3729Cq i).toQ ≤ (L3729Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3729Hwlo : ∀ i, ((L3729Cq i).toQ : ℝ) - ((L3729Lo i).toQ : ℝ) ≤ ((L3729Wq i).toQ : ℝ) := by
  intro i
  have h : (L3729Cq i).toQ - (L3729Lo i).toQ ≤ (L3729Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3729Hwhi : ∀ i, ((L3729Hi i).toQ : ℝ) - ((L3729Cq i).toQ : ℝ) ≤ ((L3729Wq i).toQ : ℝ) := by
  intro i
  have h : (L3729Hi i).toQ - (L3729Cq i).toQ ≤ (L3729Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3729Ctx : NLCtx L3729Cert :=
  mkCtx L3729Cert L3729Hlo L3729Hhi L3729Hwlo L3729Hwhi

/-- **The packed terminal accepts `L3729`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3729Term : pCheckTerm L3729W L3729Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3729TermPos : ∀ x ∈ L3729Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3729Ctx) L3729W_le L3729W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3729Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3729Shape pshapes_len)
    L3729Shape hpos hfoldPS L3729Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3729Bank {x : Fin 6 → ℝ} (hx : x ∈ L3729Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3729TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3730 -/

def L3730Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3730Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3730Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3730Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3730Cert : NLICert6 := mkRad2Cert L3730Lo L3730Hi L3730Cq L3730Wq

def L3730W : Fin 6 → PInt := rad2W L3730Cert

theorem L3730W_le : ∀ i, (L3730Cert.wq i).toQ ≤ (L3730W i).toQ := rad2W_le _

theorem L3730W_nonneg : ∀ i, 0 ≤ (L3730Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3730Wq i).toQ := by fin_cases i <;> norm_num [L3730Wq, QR.toQ]
  exact h

theorem L3730Shape : L3730Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3730Hlo : ∀ i, ((L3730Lo i).toQ : ℝ) ≤ ((L3730Cq i).toQ : ℝ) := by
  intro i
  have h : (L3730Lo i).toQ ≤ (L3730Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3730Hhi : ∀ i, ((L3730Cq i).toQ : ℝ) ≤ ((L3730Hi i).toQ : ℝ) := by
  intro i
  have h : (L3730Cq i).toQ ≤ (L3730Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3730Hwlo : ∀ i, ((L3730Cq i).toQ : ℝ) - ((L3730Lo i).toQ : ℝ) ≤ ((L3730Wq i).toQ : ℝ) := by
  intro i
  have h : (L3730Cq i).toQ - (L3730Lo i).toQ ≤ (L3730Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3730Hwhi : ∀ i, ((L3730Hi i).toQ : ℝ) - ((L3730Cq i).toQ : ℝ) ≤ ((L3730Wq i).toQ : ℝ) := by
  intro i
  have h : (L3730Hi i).toQ - (L3730Cq i).toQ ≤ (L3730Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3730Ctx : NLCtx L3730Cert :=
  mkCtx L3730Cert L3730Hlo L3730Hhi L3730Hwlo L3730Hwhi

/-- **The packed terminal accepts `L3730`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3730Term : pCheckTerm L3730W L3730Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3730TermPos : ∀ x ∈ L3730Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3730Ctx) L3730W_le L3730W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3730Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3730Shape pshapes_len)
    L3730Shape hpos hfoldPS L3730Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3730Bank {x : Fin 6 → ℝ} (hx : x ∈ L3730Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3730TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3731 -/

def L3731Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3731Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3731Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3731Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3731Cert : NLICert6 := mkRad2Cert L3731Lo L3731Hi L3731Cq L3731Wq

def L3731W : Fin 6 → PInt := rad2W L3731Cert

theorem L3731W_le : ∀ i, (L3731Cert.wq i).toQ ≤ (L3731W i).toQ := rad2W_le _

theorem L3731W_nonneg : ∀ i, 0 ≤ (L3731Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3731Wq i).toQ := by fin_cases i <;> norm_num [L3731Wq, QR.toQ]
  exact h

theorem L3731Shape : L3731Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3731Hlo : ∀ i, ((L3731Lo i).toQ : ℝ) ≤ ((L3731Cq i).toQ : ℝ) := by
  intro i
  have h : (L3731Lo i).toQ ≤ (L3731Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3731Hhi : ∀ i, ((L3731Cq i).toQ : ℝ) ≤ ((L3731Hi i).toQ : ℝ) := by
  intro i
  have h : (L3731Cq i).toQ ≤ (L3731Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3731Hwlo : ∀ i, ((L3731Cq i).toQ : ℝ) - ((L3731Lo i).toQ : ℝ) ≤ ((L3731Wq i).toQ : ℝ) := by
  intro i
  have h : (L3731Cq i).toQ - (L3731Lo i).toQ ≤ (L3731Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3731Hwhi : ∀ i, ((L3731Hi i).toQ : ℝ) - ((L3731Cq i).toQ : ℝ) ≤ ((L3731Wq i).toQ : ℝ) := by
  intro i
  have h : (L3731Hi i).toQ - (L3731Cq i).toQ ≤ (L3731Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3731Ctx : NLCtx L3731Cert :=
  mkCtx L3731Cert L3731Hlo L3731Hhi L3731Hwlo L3731Hwhi

/-- **The packed terminal accepts `L3731`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3731Term : pCheckTerm L3731W L3731Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3731TermPos : ∀ x ∈ L3731Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3731Ctx) L3731W_le L3731W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3731Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3731Shape pshapes_len)
    L3731Shape hpos hfoldPS L3731Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3731Bank {x : Fin 6 → ℝ} (hx : x ∈ L3731Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3731TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3732 -/

def L3732Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3732Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3732Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3732Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3732Cert : NLICert6 := mkRad2Cert L3732Lo L3732Hi L3732Cq L3732Wq

def L3732W : Fin 6 → PInt := rad2W L3732Cert

theorem L3732W_le : ∀ i, (L3732Cert.wq i).toQ ≤ (L3732W i).toQ := rad2W_le _

theorem L3732W_nonneg : ∀ i, 0 ≤ (L3732Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3732Wq i).toQ := by fin_cases i <;> norm_num [L3732Wq, QR.toQ]
  exact h

theorem L3732Shape : L3732Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3732Hlo : ∀ i, ((L3732Lo i).toQ : ℝ) ≤ ((L3732Cq i).toQ : ℝ) := by
  intro i
  have h : (L3732Lo i).toQ ≤ (L3732Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3732Hhi : ∀ i, ((L3732Cq i).toQ : ℝ) ≤ ((L3732Hi i).toQ : ℝ) := by
  intro i
  have h : (L3732Cq i).toQ ≤ (L3732Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3732Hwlo : ∀ i, ((L3732Cq i).toQ : ℝ) - ((L3732Lo i).toQ : ℝ) ≤ ((L3732Wq i).toQ : ℝ) := by
  intro i
  have h : (L3732Cq i).toQ - (L3732Lo i).toQ ≤ (L3732Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3732Hwhi : ∀ i, ((L3732Hi i).toQ : ℝ) - ((L3732Cq i).toQ : ℝ) ≤ ((L3732Wq i).toQ : ℝ) := by
  intro i
  have h : (L3732Hi i).toQ - (L3732Cq i).toQ ≤ (L3732Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3732Ctx : NLCtx L3732Cert :=
  mkCtx L3732Cert L3732Hlo L3732Hhi L3732Hwlo L3732Hwhi

/-- **The packed terminal accepts `L3732`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3732Term : pCheckTerm L3732W L3732Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3732TermPos : ∀ x ∈ L3732Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3732Ctx) L3732W_le L3732W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3732Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3732Shape pshapes_len)
    L3732Shape hpos hfoldPS L3732Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3732Bank {x : Fin 6 → ℝ} (hx : x ∈ L3732Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3732TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3733 -/

def L3733Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3733Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3733Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3733Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3733Cert : NLICert6 := mkRad2Cert L3733Lo L3733Hi L3733Cq L3733Wq

def L3733W : Fin 6 → PInt := rad2W L3733Cert

theorem L3733W_le : ∀ i, (L3733Cert.wq i).toQ ≤ (L3733W i).toQ := rad2W_le _

theorem L3733W_nonneg : ∀ i, 0 ≤ (L3733Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3733Wq i).toQ := by fin_cases i <;> norm_num [L3733Wq, QR.toQ]
  exact h

theorem L3733Shape : L3733Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3733Hlo : ∀ i, ((L3733Lo i).toQ : ℝ) ≤ ((L3733Cq i).toQ : ℝ) := by
  intro i
  have h : (L3733Lo i).toQ ≤ (L3733Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3733Hhi : ∀ i, ((L3733Cq i).toQ : ℝ) ≤ ((L3733Hi i).toQ : ℝ) := by
  intro i
  have h : (L3733Cq i).toQ ≤ (L3733Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3733Hwlo : ∀ i, ((L3733Cq i).toQ : ℝ) - ((L3733Lo i).toQ : ℝ) ≤ ((L3733Wq i).toQ : ℝ) := by
  intro i
  have h : (L3733Cq i).toQ - (L3733Lo i).toQ ≤ (L3733Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3733Hwhi : ∀ i, ((L3733Hi i).toQ : ℝ) - ((L3733Cq i).toQ : ℝ) ≤ ((L3733Wq i).toQ : ℝ) := by
  intro i
  have h : (L3733Hi i).toQ - (L3733Cq i).toQ ≤ (L3733Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3733Ctx : NLCtx L3733Cert :=
  mkCtx L3733Cert L3733Hlo L3733Hhi L3733Hwlo L3733Hwhi

/-- **The packed terminal accepts `L3733`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3733Term : pCheckTerm L3733W L3733Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3733TermPos : ∀ x ∈ L3733Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3733Ctx) L3733W_le L3733W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3733Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3733Shape pshapes_len)
    L3733Shape hpos hfoldPS L3733Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3733Bank {x : Fin 6 → ℝ} (hx : x ∈ L3733Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3733TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3734 -/

def L3734Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3734Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3734Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3734Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3734Cert : NLICert6 := mkRad2Cert L3734Lo L3734Hi L3734Cq L3734Wq

def L3734W : Fin 6 → PInt := rad2W L3734Cert

theorem L3734W_le : ∀ i, (L3734Cert.wq i).toQ ≤ (L3734W i).toQ := rad2W_le _

theorem L3734W_nonneg : ∀ i, 0 ≤ (L3734Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3734Wq i).toQ := by fin_cases i <;> norm_num [L3734Wq, QR.toQ]
  exact h

theorem L3734Shape : L3734Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3734Hlo : ∀ i, ((L3734Lo i).toQ : ℝ) ≤ ((L3734Cq i).toQ : ℝ) := by
  intro i
  have h : (L3734Lo i).toQ ≤ (L3734Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3734Hhi : ∀ i, ((L3734Cq i).toQ : ℝ) ≤ ((L3734Hi i).toQ : ℝ) := by
  intro i
  have h : (L3734Cq i).toQ ≤ (L3734Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3734Hwlo : ∀ i, ((L3734Cq i).toQ : ℝ) - ((L3734Lo i).toQ : ℝ) ≤ ((L3734Wq i).toQ : ℝ) := by
  intro i
  have h : (L3734Cq i).toQ - (L3734Lo i).toQ ≤ (L3734Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3734Hwhi : ∀ i, ((L3734Hi i).toQ : ℝ) - ((L3734Cq i).toQ : ℝ) ≤ ((L3734Wq i).toQ : ℝ) := by
  intro i
  have h : (L3734Hi i).toQ - (L3734Cq i).toQ ≤ (L3734Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3734Ctx : NLCtx L3734Cert :=
  mkCtx L3734Cert L3734Hlo L3734Hhi L3734Hwlo L3734Hwhi

/-- **The packed terminal accepts `L3734`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3734Term : pCheckTerm L3734W L3734Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3734TermPos : ∀ x ∈ L3734Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3734Ctx) L3734W_le L3734W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3734Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3734Shape pshapes_len)
    L3734Shape hpos hfoldPS L3734Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3734Bank {x : Fin 6 → ℝ} (hx : x ∈ L3734Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3734TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3735 -/

def L3735Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3735Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3735Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3735Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3735Cert : NLICert6 := mkRad2Cert L3735Lo L3735Hi L3735Cq L3735Wq

def L3735W : Fin 6 → PInt := rad2W L3735Cert

theorem L3735W_le : ∀ i, (L3735Cert.wq i).toQ ≤ (L3735W i).toQ := rad2W_le _

theorem L3735W_nonneg : ∀ i, 0 ≤ (L3735Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3735Wq i).toQ := by fin_cases i <;> norm_num [L3735Wq, QR.toQ]
  exact h

theorem L3735Shape : L3735Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3735Hlo : ∀ i, ((L3735Lo i).toQ : ℝ) ≤ ((L3735Cq i).toQ : ℝ) := by
  intro i
  have h : (L3735Lo i).toQ ≤ (L3735Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3735Hhi : ∀ i, ((L3735Cq i).toQ : ℝ) ≤ ((L3735Hi i).toQ : ℝ) := by
  intro i
  have h : (L3735Cq i).toQ ≤ (L3735Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3735Hwlo : ∀ i, ((L3735Cq i).toQ : ℝ) - ((L3735Lo i).toQ : ℝ) ≤ ((L3735Wq i).toQ : ℝ) := by
  intro i
  have h : (L3735Cq i).toQ - (L3735Lo i).toQ ≤ (L3735Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3735Hwhi : ∀ i, ((L3735Hi i).toQ : ℝ) - ((L3735Cq i).toQ : ℝ) ≤ ((L3735Wq i).toQ : ℝ) := by
  intro i
  have h : (L3735Hi i).toQ - (L3735Cq i).toQ ≤ (L3735Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3735Ctx : NLCtx L3735Cert :=
  mkCtx L3735Cert L3735Hlo L3735Hhi L3735Hwlo L3735Hwhi

/-- **The packed terminal accepts `L3735`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3735Term : pCheckTerm L3735W L3735Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3735TermPos : ∀ x ∈ L3735Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3735Ctx) L3735W_le L3735W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3735Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3735Shape pshapes_len)
    L3735Shape hpos hfoldPS L3735Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3735Bank {x : Fin 6 → ℝ} (hx : x ∈ L3735Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3735TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3736 -/

def L3736Lo : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L3736Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3736Cq : Fin 6 → QR := ![⟨(399779 : Int), 159999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(27285119 : Int), 9999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L3736Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 9999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L3736Cert : NLICert6 := mkRad2Cert L3736Lo L3736Hi L3736Cq L3736Wq

def L3736W : Fin 6 → PInt := rad2W L3736Cert

theorem L3736W_le : ∀ i, (L3736Cert.wq i).toQ ≤ (L3736W i).toQ := rad2W_le _

theorem L3736W_nonneg : ∀ i, 0 ≤ (L3736Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3736Wq i).toQ := by fin_cases i <;> norm_num [L3736Wq, QR.toQ]
  exact h

theorem L3736Shape : L3736Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3736Hlo : ∀ i, ((L3736Lo i).toQ : ℝ) ≤ ((L3736Cq i).toQ : ℝ) := by
  intro i
  have h : (L3736Lo i).toQ ≤ (L3736Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3736Hhi : ∀ i, ((L3736Cq i).toQ : ℝ) ≤ ((L3736Hi i).toQ : ℝ) := by
  intro i
  have h : (L3736Cq i).toQ ≤ (L3736Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3736Hwlo : ∀ i, ((L3736Cq i).toQ : ℝ) - ((L3736Lo i).toQ : ℝ) ≤ ((L3736Wq i).toQ : ℝ) := by
  intro i
  have h : (L3736Cq i).toQ - (L3736Lo i).toQ ≤ (L3736Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3736Hwhi : ∀ i, ((L3736Hi i).toQ : ℝ) - ((L3736Cq i).toQ : ℝ) ≤ ((L3736Wq i).toQ : ℝ) := by
  intro i
  have h : (L3736Hi i).toQ - (L3736Cq i).toQ ≤ (L3736Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3736Ctx : NLCtx L3736Cert :=
  mkCtx L3736Cert L3736Hlo L3736Hhi L3736Hwlo L3736Hwhi

/-- **The packed terminal accepts `L3736`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3736Term : pCheckTerm L3736W L3736Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3736TermPos : ∀ x ∈ L3736Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3736Ctx) L3736W_le L3736W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3736Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3736Shape pshapes_len)
    L3736Shape hpos hfoldPS L3736Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3736Bank {x : Fin 6 → ℝ} (hx : x ∈ L3736Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3736TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3737 -/

def L3737Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L3737Hi : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3737Cq : Fin 6 → QR := ![⟨(16141 : Int), 6399⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L3737Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L3737Cert : NLICert6 := mkRad2Cert L3737Lo L3737Hi L3737Cq L3737Wq

def L3737W : Fin 6 → PInt := rad2W L3737Cert

theorem L3737W_le : ∀ i, (L3737Cert.wq i).toQ ≤ (L3737W i).toQ := rad2W_le _

theorem L3737W_nonneg : ∀ i, 0 ≤ (L3737Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3737Wq i).toQ := by fin_cases i <;> norm_num [L3737Wq, QR.toQ]
  exact h

theorem L3737Shape : L3737Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3737Hlo : ∀ i, ((L3737Lo i).toQ : ℝ) ≤ ((L3737Cq i).toQ : ℝ) := by
  intro i
  have h : (L3737Lo i).toQ ≤ (L3737Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3737Hhi : ∀ i, ((L3737Cq i).toQ : ℝ) ≤ ((L3737Hi i).toQ : ℝ) := by
  intro i
  have h : (L3737Cq i).toQ ≤ (L3737Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3737Hwlo : ∀ i, ((L3737Cq i).toQ : ℝ) - ((L3737Lo i).toQ : ℝ) ≤ ((L3737Wq i).toQ : ℝ) := by
  intro i
  have h : (L3737Cq i).toQ - (L3737Lo i).toQ ≤ (L3737Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3737Hwhi : ∀ i, ((L3737Hi i).toQ : ℝ) - ((L3737Cq i).toQ : ℝ) ≤ ((L3737Wq i).toQ : ℝ) := by
  intro i
  have h : (L3737Hi i).toQ - (L3737Cq i).toQ ≤ (L3737Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3737Ctx : NLCtx L3737Cert :=
  mkCtx L3737Cert L3737Hlo L3737Hhi L3737Hwlo L3737Hwhi

/-- **The packed terminal accepts `L3737`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3737Term : pCheckTerm L3737W L3737Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3737TermPos : ∀ x ∈ L3737Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3737Ctx) L3737W_le L3737W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3737Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3737Shape pshapes_len)
    L3737Shape hpos hfoldPS L3737Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3737Bank {x : Fin 6 → ℝ} (hx : x ∈ L3737Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3737TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3738 -/

def L3738Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L3738Hi : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3738Cq : Fin 6 → QR := ![⟨(16141 : Int), 6399⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L3738Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L3738Cert : NLICert6 := mkRad2Cert L3738Lo L3738Hi L3738Cq L3738Wq

def L3738W : Fin 6 → PInt := rad2W L3738Cert

theorem L3738W_le : ∀ i, (L3738Cert.wq i).toQ ≤ (L3738W i).toQ := rad2W_le _

theorem L3738W_nonneg : ∀ i, 0 ≤ (L3738Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3738Wq i).toQ := by fin_cases i <;> norm_num [L3738Wq, QR.toQ]
  exact h

theorem L3738Shape : L3738Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3738Hlo : ∀ i, ((L3738Lo i).toQ : ℝ) ≤ ((L3738Cq i).toQ : ℝ) := by
  intro i
  have h : (L3738Lo i).toQ ≤ (L3738Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3738Hhi : ∀ i, ((L3738Cq i).toQ : ℝ) ≤ ((L3738Hi i).toQ : ℝ) := by
  intro i
  have h : (L3738Cq i).toQ ≤ (L3738Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3738Hwlo : ∀ i, ((L3738Cq i).toQ : ℝ) - ((L3738Lo i).toQ : ℝ) ≤ ((L3738Wq i).toQ : ℝ) := by
  intro i
  have h : (L3738Cq i).toQ - (L3738Lo i).toQ ≤ (L3738Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3738Hwhi : ∀ i, ((L3738Hi i).toQ : ℝ) - ((L3738Cq i).toQ : ℝ) ≤ ((L3738Wq i).toQ : ℝ) := by
  intro i
  have h : (L3738Hi i).toQ - (L3738Cq i).toQ ≤ (L3738Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3738Ctx : NLCtx L3738Cert :=
  mkCtx L3738Cert L3738Hlo L3738Hhi L3738Hwlo L3738Hwhi

/-- **The packed terminal accepts `L3738`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3738Term : pCheckTerm L3738W L3738Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3738TermPos : ∀ x ∈ L3738Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3738Ctx) L3738W_le L3738W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3738Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3738Shape pshapes_len)
    L3738Shape hpos hfoldPS L3738Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3738Bank {x : Fin 6 → ℝ} (hx : x ∈ L3738Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3738TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3739 -/

def L3739Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L3739Hi : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L3739Cq : Fin 6 → QR := ![⟨(16141 : Int), 6399⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L3739Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L3739Cert : NLICert6 := mkRad2Cert L3739Lo L3739Hi L3739Cq L3739Wq

def L3739W : Fin 6 → PInt := rad2W L3739Cert

theorem L3739W_le : ∀ i, (L3739Cert.wq i).toQ ≤ (L3739W i).toQ := rad2W_le _

theorem L3739W_nonneg : ∀ i, 0 ≤ (L3739Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3739Wq i).toQ := by fin_cases i <;> norm_num [L3739Wq, QR.toQ]
  exact h

theorem L3739Shape : L3739Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3739Hlo : ∀ i, ((L3739Lo i).toQ : ℝ) ≤ ((L3739Cq i).toQ : ℝ) := by
  intro i
  have h : (L3739Lo i).toQ ≤ (L3739Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3739Hhi : ∀ i, ((L3739Cq i).toQ : ℝ) ≤ ((L3739Hi i).toQ : ℝ) := by
  intro i
  have h : (L3739Cq i).toQ ≤ (L3739Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3739Hwlo : ∀ i, ((L3739Cq i).toQ : ℝ) - ((L3739Lo i).toQ : ℝ) ≤ ((L3739Wq i).toQ : ℝ) := by
  intro i
  have h : (L3739Cq i).toQ - (L3739Lo i).toQ ≤ (L3739Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3739Hwhi : ∀ i, ((L3739Hi i).toQ : ℝ) - ((L3739Cq i).toQ : ℝ) ≤ ((L3739Wq i).toQ : ℝ) := by
  intro i
  have h : (L3739Hi i).toQ - (L3739Cq i).toQ ≤ (L3739Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3739Ctx : NLCtx L3739Cert :=
  mkCtx L3739Cert L3739Hlo L3739Hhi L3739Hwlo L3739Hwhi

/-- **The packed terminal accepts `L3739`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3739Term : pCheckTerm L3739W L3739Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3739TermPos : ∀ x ∈ L3739Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3739Ctx) L3739W_le L3739W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3739Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3739Shape pshapes_len)
    L3739Shape hpos hfoldPS L3739Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3739Bank {x : Fin 6 → ℝ} (hx : x ∈ L3739Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3739TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3740 -/

def L3740Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L3740Hi : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L3740Cq : Fin 6 → QR := ![⟨(16141 : Int), 6399⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L3740Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L3740Cert : NLICert6 := mkRad2Cert L3740Lo L3740Hi L3740Cq L3740Wq

def L3740W : Fin 6 → PInt := rad2W L3740Cert

theorem L3740W_le : ∀ i, (L3740Cert.wq i).toQ ≤ (L3740W i).toQ := rad2W_le _

theorem L3740W_nonneg : ∀ i, 0 ≤ (L3740Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3740Wq i).toQ := by fin_cases i <;> norm_num [L3740Wq, QR.toQ]
  exact h

theorem L3740Shape : L3740Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3740Hlo : ∀ i, ((L3740Lo i).toQ : ℝ) ≤ ((L3740Cq i).toQ : ℝ) := by
  intro i
  have h : (L3740Lo i).toQ ≤ (L3740Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3740Hhi : ∀ i, ((L3740Cq i).toQ : ℝ) ≤ ((L3740Hi i).toQ : ℝ) := by
  intro i
  have h : (L3740Cq i).toQ ≤ (L3740Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3740Hwlo : ∀ i, ((L3740Cq i).toQ : ℝ) - ((L3740Lo i).toQ : ℝ) ≤ ((L3740Wq i).toQ : ℝ) := by
  intro i
  have h : (L3740Cq i).toQ - (L3740Lo i).toQ ≤ (L3740Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3740Hwhi : ∀ i, ((L3740Hi i).toQ : ℝ) - ((L3740Cq i).toQ : ℝ) ≤ ((L3740Wq i).toQ : ℝ) := by
  intro i
  have h : (L3740Hi i).toQ - (L3740Cq i).toQ ≤ (L3740Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3740Ctx : NLCtx L3740Cert :=
  mkCtx L3740Cert L3740Hlo L3740Hhi L3740Hwlo L3740Hwhi

/-- **The packed terminal accepts `L3740`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3740Term : pCheckTerm L3740W L3740Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3740TermPos : ∀ x ∈ L3740Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3740Ctx) L3740W_le L3740W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3740Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3740Shape pshapes_len)
    L3740Shape hpos hfoldPS L3740Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3740Bank {x : Fin 6 → ℝ} (hx : x ∈ L3740Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3740TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3741 -/

def L3741Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L3741Hi : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3741Cq : Fin 6 → QR := ![⟨(411017 : Int), 159999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(26841051 : Int), 9999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L3741Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 9999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L3741Cert : NLICert6 := mkRad2Cert L3741Lo L3741Hi L3741Cq L3741Wq

def L3741W : Fin 6 → PInt := rad2W L3741Cert

theorem L3741W_le : ∀ i, (L3741Cert.wq i).toQ ≤ (L3741W i).toQ := rad2W_le _

theorem L3741W_nonneg : ∀ i, 0 ≤ (L3741Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3741Wq i).toQ := by fin_cases i <;> norm_num [L3741Wq, QR.toQ]
  exact h

theorem L3741Shape : L3741Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3741Hlo : ∀ i, ((L3741Lo i).toQ : ℝ) ≤ ((L3741Cq i).toQ : ℝ) := by
  intro i
  have h : (L3741Lo i).toQ ≤ (L3741Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3741Hhi : ∀ i, ((L3741Cq i).toQ : ℝ) ≤ ((L3741Hi i).toQ : ℝ) := by
  intro i
  have h : (L3741Cq i).toQ ≤ (L3741Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3741Hwlo : ∀ i, ((L3741Cq i).toQ : ℝ) - ((L3741Lo i).toQ : ℝ) ≤ ((L3741Wq i).toQ : ℝ) := by
  intro i
  have h : (L3741Cq i).toQ - (L3741Lo i).toQ ≤ (L3741Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3741Hwhi : ∀ i, ((L3741Hi i).toQ : ℝ) - ((L3741Cq i).toQ : ℝ) ≤ ((L3741Wq i).toQ : ℝ) := by
  intro i
  have h : (L3741Hi i).toQ - (L3741Cq i).toQ ≤ (L3741Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3741Ctx : NLCtx L3741Cert :=
  mkCtx L3741Cert L3741Hlo L3741Hhi L3741Hwlo L3741Hwhi

/-- **The packed terminal accepts `L3741`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3741Term : pCheckTerm L3741W L3741Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3741TermPos : ∀ x ∈ L3741Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3741Ctx) L3741W_le L3741W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3741Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3741Shape pshapes_len)
    L3741Shape hpos hfoldPS L3741Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3741Bank {x : Fin 6 → ℝ} (hx : x ∈ L3741Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3741TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3742 -/

def L3742Lo : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L3742Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L3742Cq : Fin 6 → QR := ![⟨(414763 : Int), 159999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L3742Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L3742Cert : NLICert6 := mkRad2Cert L3742Lo L3742Hi L3742Cq L3742Wq

def L3742W : Fin 6 → PInt := rad2W L3742Cert

theorem L3742W_le : ∀ i, (L3742Cert.wq i).toQ ≤ (L3742W i).toQ := rad2W_le _

theorem L3742W_nonneg : ∀ i, 0 ≤ (L3742Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3742Wq i).toQ := by fin_cases i <;> norm_num [L3742Wq, QR.toQ]
  exact h

theorem L3742Shape : L3742Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3742Hlo : ∀ i, ((L3742Lo i).toQ : ℝ) ≤ ((L3742Cq i).toQ : ℝ) := by
  intro i
  have h : (L3742Lo i).toQ ≤ (L3742Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3742Hhi : ∀ i, ((L3742Cq i).toQ : ℝ) ≤ ((L3742Hi i).toQ : ℝ) := by
  intro i
  have h : (L3742Cq i).toQ ≤ (L3742Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3742Hwlo : ∀ i, ((L3742Cq i).toQ : ℝ) - ((L3742Lo i).toQ : ℝ) ≤ ((L3742Wq i).toQ : ℝ) := by
  intro i
  have h : (L3742Cq i).toQ - (L3742Lo i).toQ ≤ (L3742Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3742Hwhi : ∀ i, ((L3742Hi i).toQ : ℝ) - ((L3742Cq i).toQ : ℝ) ≤ ((L3742Wq i).toQ : ℝ) := by
  intro i
  have h : (L3742Hi i).toQ - (L3742Cq i).toQ ≤ (L3742Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3742Ctx : NLCtx L3742Cert :=
  mkCtx L3742Cert L3742Hlo L3742Hhi L3742Hwlo L3742Hwhi

/-- **The packed terminal accepts `L3742`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3742Term : pCheckTerm L3742W L3742Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3742TermPos : ∀ x ∈ L3742Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3742Ctx) L3742W_le L3742W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3742Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3742Shape pshapes_len)
    L3742Shape hpos hfoldPS L3742Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3742Bank {x : Fin 6 → ℝ} (hx : x ∈ L3742Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3742TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3743 -/

def L3743Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3743Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L3743Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L3743Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L3743Cert : NLICert6 := mkRad2Cert L3743Lo L3743Hi L3743Cq L3743Wq

def L3743W : Fin 6 → PInt := rad2W L3743Cert

theorem L3743W_le : ∀ i, (L3743Cert.wq i).toQ ≤ (L3743W i).toQ := rad2W_le _

theorem L3743W_nonneg : ∀ i, 0 ≤ (L3743Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3743Wq i).toQ := by fin_cases i <;> norm_num [L3743Wq, QR.toQ]
  exact h

theorem L3743Shape : L3743Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3743Hlo : ∀ i, ((L3743Lo i).toQ : ℝ) ≤ ((L3743Cq i).toQ : ℝ) := by
  intro i
  have h : (L3743Lo i).toQ ≤ (L3743Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3743Hhi : ∀ i, ((L3743Cq i).toQ : ℝ) ≤ ((L3743Hi i).toQ : ℝ) := by
  intro i
  have h : (L3743Cq i).toQ ≤ (L3743Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3743Hwlo : ∀ i, ((L3743Cq i).toQ : ℝ) - ((L3743Lo i).toQ : ℝ) ≤ ((L3743Wq i).toQ : ℝ) := by
  intro i
  have h : (L3743Cq i).toQ - (L3743Lo i).toQ ≤ (L3743Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3743Hwhi : ∀ i, ((L3743Hi i).toQ : ℝ) - ((L3743Cq i).toQ : ℝ) ≤ ((L3743Wq i).toQ : ℝ) := by
  intro i
  have h : (L3743Hi i).toQ - (L3743Cq i).toQ ≤ (L3743Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3743Ctx : NLCtx L3743Cert :=
  mkCtx L3743Cert L3743Hlo L3743Hhi L3743Hwlo L3743Hwhi

/-- **The packed terminal accepts `L3743`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3743Term : pCheckTerm L3743W L3743Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3743TermPos : ∀ x ∈ L3743Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3743Ctx) L3743W_le L3743W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3743Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3743Shape pshapes_len)
    L3743Shape hpos hfoldPS L3743Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3743Bank {x : Fin 6 → ℝ} (hx : x ∈ L3743Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3743TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
