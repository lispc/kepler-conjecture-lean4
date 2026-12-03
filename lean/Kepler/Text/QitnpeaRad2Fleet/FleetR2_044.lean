/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_044 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0704 -/

def L0704Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0704Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0704Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0704Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0704Cert : NLICert6 := mkRad2Cert L0704Lo L0704Hi L0704Cq L0704Wq

def L0704W : Fin 6 → PInt := rad2W L0704Cert

theorem L0704W_le : ∀ i, (L0704Cert.wq i).toQ ≤ (L0704W i).toQ := rad2W_le _

theorem L0704W_nonneg : ∀ i, 0 ≤ (L0704Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0704Wq i).toQ := by fin_cases i <;> norm_num [L0704Wq, QR.toQ]
  exact h

theorem L0704Shape : L0704Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0704Hlo : ∀ i, ((L0704Lo i).toQ : ℝ) ≤ ((L0704Cq i).toQ : ℝ) := by
  intro i
  have h : (L0704Lo i).toQ ≤ (L0704Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0704Hhi : ∀ i, ((L0704Cq i).toQ : ℝ) ≤ ((L0704Hi i).toQ : ℝ) := by
  intro i
  have h : (L0704Cq i).toQ ≤ (L0704Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0704Hwlo : ∀ i, ((L0704Cq i).toQ : ℝ) - ((L0704Lo i).toQ : ℝ) ≤ ((L0704Wq i).toQ : ℝ) := by
  intro i
  have h : (L0704Cq i).toQ - (L0704Lo i).toQ ≤ (L0704Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0704Hwhi : ∀ i, ((L0704Hi i).toQ : ℝ) - ((L0704Cq i).toQ : ℝ) ≤ ((L0704Wq i).toQ : ℝ) := by
  intro i
  have h : (L0704Hi i).toQ - (L0704Cq i).toQ ≤ (L0704Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0704Ctx : NLCtx L0704Cert :=
  mkCtx L0704Cert L0704Hlo L0704Hhi L0704Hwlo L0704Hwhi

/-- **The packed terminal accepts `L0704`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0704Term : pCheckTerm L0704W L0704Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0704TermPos : ∀ x ∈ L0704Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0704Ctx) L0704W_le L0704W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0704Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0704Shape pshapes_len)
    L0704Shape hpos hfoldPS L0704Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0704Bank {x : Fin 6 → ℝ} (hx : x ∈ L0704Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0704TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0705 -/

def L0705Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0705Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0705Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0705Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0705Cert : NLICert6 := mkRad2Cert L0705Lo L0705Hi L0705Cq L0705Wq

def L0705W : Fin 6 → PInt := rad2W L0705Cert

theorem L0705W_le : ∀ i, (L0705Cert.wq i).toQ ≤ (L0705W i).toQ := rad2W_le _

theorem L0705W_nonneg : ∀ i, 0 ≤ (L0705Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0705Wq i).toQ := by fin_cases i <;> norm_num [L0705Wq, QR.toQ]
  exact h

theorem L0705Shape : L0705Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0705Hlo : ∀ i, ((L0705Lo i).toQ : ℝ) ≤ ((L0705Cq i).toQ : ℝ) := by
  intro i
  have h : (L0705Lo i).toQ ≤ (L0705Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0705Hhi : ∀ i, ((L0705Cq i).toQ : ℝ) ≤ ((L0705Hi i).toQ : ℝ) := by
  intro i
  have h : (L0705Cq i).toQ ≤ (L0705Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0705Hwlo : ∀ i, ((L0705Cq i).toQ : ℝ) - ((L0705Lo i).toQ : ℝ) ≤ ((L0705Wq i).toQ : ℝ) := by
  intro i
  have h : (L0705Cq i).toQ - (L0705Lo i).toQ ≤ (L0705Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0705Hwhi : ∀ i, ((L0705Hi i).toQ : ℝ) - ((L0705Cq i).toQ : ℝ) ≤ ((L0705Wq i).toQ : ℝ) := by
  intro i
  have h : (L0705Hi i).toQ - (L0705Cq i).toQ ≤ (L0705Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0705Ctx : NLCtx L0705Cert :=
  mkCtx L0705Cert L0705Hlo L0705Hhi L0705Hwlo L0705Hwhi

/-- **The packed terminal accepts `L0705`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0705Term : pCheckTerm L0705W L0705Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0705TermPos : ∀ x ∈ L0705Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0705Ctx) L0705W_le L0705W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0705Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0705Shape pshapes_len)
    L0705Shape hpos hfoldPS L0705Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0705Bank {x : Fin 6 → ℝ} (hx : x ∈ L0705Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0705TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0706 -/

def L0706Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0706Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0706Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0706Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0706Cert : NLICert6 := mkRad2Cert L0706Lo L0706Hi L0706Cq L0706Wq

def L0706W : Fin 6 → PInt := rad2W L0706Cert

theorem L0706W_le : ∀ i, (L0706Cert.wq i).toQ ≤ (L0706W i).toQ := rad2W_le _

theorem L0706W_nonneg : ∀ i, 0 ≤ (L0706Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0706Wq i).toQ := by fin_cases i <;> norm_num [L0706Wq, QR.toQ]
  exact h

theorem L0706Shape : L0706Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0706Hlo : ∀ i, ((L0706Lo i).toQ : ℝ) ≤ ((L0706Cq i).toQ : ℝ) := by
  intro i
  have h : (L0706Lo i).toQ ≤ (L0706Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0706Hhi : ∀ i, ((L0706Cq i).toQ : ℝ) ≤ ((L0706Hi i).toQ : ℝ) := by
  intro i
  have h : (L0706Cq i).toQ ≤ (L0706Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0706Hwlo : ∀ i, ((L0706Cq i).toQ : ℝ) - ((L0706Lo i).toQ : ℝ) ≤ ((L0706Wq i).toQ : ℝ) := by
  intro i
  have h : (L0706Cq i).toQ - (L0706Lo i).toQ ≤ (L0706Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0706Hwhi : ∀ i, ((L0706Hi i).toQ : ℝ) - ((L0706Cq i).toQ : ℝ) ≤ ((L0706Wq i).toQ : ℝ) := by
  intro i
  have h : (L0706Hi i).toQ - (L0706Cq i).toQ ≤ (L0706Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0706Ctx : NLCtx L0706Cert :=
  mkCtx L0706Cert L0706Hlo L0706Hhi L0706Hwlo L0706Hwhi

/-- **The packed terminal accepts `L0706`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0706Term : pCheckTerm L0706W L0706Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0706TermPos : ∀ x ∈ L0706Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0706Ctx) L0706W_le L0706W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0706Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0706Shape pshapes_len)
    L0706Shape hpos hfoldPS L0706Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0706Bank {x : Fin 6 → ℝ} (hx : x ∈ L0706Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0706TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0707 -/

def L0707Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0707Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0707Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0707Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0707Cert : NLICert6 := mkRad2Cert L0707Lo L0707Hi L0707Cq L0707Wq

def L0707W : Fin 6 → PInt := rad2W L0707Cert

theorem L0707W_le : ∀ i, (L0707Cert.wq i).toQ ≤ (L0707W i).toQ := rad2W_le _

theorem L0707W_nonneg : ∀ i, 0 ≤ (L0707Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0707Wq i).toQ := by fin_cases i <;> norm_num [L0707Wq, QR.toQ]
  exact h

theorem L0707Shape : L0707Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0707Hlo : ∀ i, ((L0707Lo i).toQ : ℝ) ≤ ((L0707Cq i).toQ : ℝ) := by
  intro i
  have h : (L0707Lo i).toQ ≤ (L0707Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0707Hhi : ∀ i, ((L0707Cq i).toQ : ℝ) ≤ ((L0707Hi i).toQ : ℝ) := by
  intro i
  have h : (L0707Cq i).toQ ≤ (L0707Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0707Hwlo : ∀ i, ((L0707Cq i).toQ : ℝ) - ((L0707Lo i).toQ : ℝ) ≤ ((L0707Wq i).toQ : ℝ) := by
  intro i
  have h : (L0707Cq i).toQ - (L0707Lo i).toQ ≤ (L0707Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0707Hwhi : ∀ i, ((L0707Hi i).toQ : ℝ) - ((L0707Cq i).toQ : ℝ) ≤ ((L0707Wq i).toQ : ℝ) := by
  intro i
  have h : (L0707Hi i).toQ - (L0707Cq i).toQ ≤ (L0707Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0707Ctx : NLCtx L0707Cert :=
  mkCtx L0707Cert L0707Hlo L0707Hhi L0707Hwlo L0707Hwhi

/-- **The packed terminal accepts `L0707`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0707Term : pCheckTerm L0707W L0707Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0707TermPos : ∀ x ∈ L0707Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0707Ctx) L0707W_le L0707W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0707Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0707Shape pshapes_len)
    L0707Shape hpos hfoldPS L0707Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0707Bank {x : Fin 6 → ℝ} (hx : x ∈ L0707Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0707TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0708 -/

def L0708Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0708Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0708Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0708Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0708Cert : NLICert6 := mkRad2Cert L0708Lo L0708Hi L0708Cq L0708Wq

def L0708W : Fin 6 → PInt := rad2W L0708Cert

theorem L0708W_le : ∀ i, (L0708Cert.wq i).toQ ≤ (L0708W i).toQ := rad2W_le _

theorem L0708W_nonneg : ∀ i, 0 ≤ (L0708Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0708Wq i).toQ := by fin_cases i <;> norm_num [L0708Wq, QR.toQ]
  exact h

theorem L0708Shape : L0708Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0708Hlo : ∀ i, ((L0708Lo i).toQ : ℝ) ≤ ((L0708Cq i).toQ : ℝ) := by
  intro i
  have h : (L0708Lo i).toQ ≤ (L0708Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0708Hhi : ∀ i, ((L0708Cq i).toQ : ℝ) ≤ ((L0708Hi i).toQ : ℝ) := by
  intro i
  have h : (L0708Cq i).toQ ≤ (L0708Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0708Hwlo : ∀ i, ((L0708Cq i).toQ : ℝ) - ((L0708Lo i).toQ : ℝ) ≤ ((L0708Wq i).toQ : ℝ) := by
  intro i
  have h : (L0708Cq i).toQ - (L0708Lo i).toQ ≤ (L0708Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0708Hwhi : ∀ i, ((L0708Hi i).toQ : ℝ) - ((L0708Cq i).toQ : ℝ) ≤ ((L0708Wq i).toQ : ℝ) := by
  intro i
  have h : (L0708Hi i).toQ - (L0708Cq i).toQ ≤ (L0708Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0708Ctx : NLCtx L0708Cert :=
  mkCtx L0708Cert L0708Hlo L0708Hhi L0708Hwlo L0708Hwhi

/-- **The packed terminal accepts `L0708`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0708Term : pCheckTerm L0708W L0708Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0708TermPos : ∀ x ∈ L0708Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0708Ctx) L0708W_le L0708W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0708Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0708Shape pshapes_len)
    L0708Shape hpos hfoldPS L0708Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0708Bank {x : Fin 6 → ℝ} (hx : x ∈ L0708Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0708TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0709 -/

def L0709Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0709Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0709Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0709Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0709Cert : NLICert6 := mkRad2Cert L0709Lo L0709Hi L0709Cq L0709Wq

def L0709W : Fin 6 → PInt := rad2W L0709Cert

theorem L0709W_le : ∀ i, (L0709Cert.wq i).toQ ≤ (L0709W i).toQ := rad2W_le _

theorem L0709W_nonneg : ∀ i, 0 ≤ (L0709Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0709Wq i).toQ := by fin_cases i <;> norm_num [L0709Wq, QR.toQ]
  exact h

theorem L0709Shape : L0709Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0709Hlo : ∀ i, ((L0709Lo i).toQ : ℝ) ≤ ((L0709Cq i).toQ : ℝ) := by
  intro i
  have h : (L0709Lo i).toQ ≤ (L0709Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0709Hhi : ∀ i, ((L0709Cq i).toQ : ℝ) ≤ ((L0709Hi i).toQ : ℝ) := by
  intro i
  have h : (L0709Cq i).toQ ≤ (L0709Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0709Hwlo : ∀ i, ((L0709Cq i).toQ : ℝ) - ((L0709Lo i).toQ : ℝ) ≤ ((L0709Wq i).toQ : ℝ) := by
  intro i
  have h : (L0709Cq i).toQ - (L0709Lo i).toQ ≤ (L0709Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0709Hwhi : ∀ i, ((L0709Hi i).toQ : ℝ) - ((L0709Cq i).toQ : ℝ) ≤ ((L0709Wq i).toQ : ℝ) := by
  intro i
  have h : (L0709Hi i).toQ - (L0709Cq i).toQ ≤ (L0709Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0709Ctx : NLCtx L0709Cert :=
  mkCtx L0709Cert L0709Hlo L0709Hhi L0709Hwlo L0709Hwhi

/-- **The packed terminal accepts `L0709`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0709Term : pCheckTerm L0709W L0709Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0709TermPos : ∀ x ∈ L0709Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0709Ctx) L0709W_le L0709W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0709Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0709Shape pshapes_len)
    L0709Shape hpos hfoldPS L0709Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0709Bank {x : Fin 6 → ℝ} (hx : x ∈ L0709Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0709TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0710 -/

def L0710Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0710Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0710Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0710Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0710Cert : NLICert6 := mkRad2Cert L0710Lo L0710Hi L0710Cq L0710Wq

def L0710W : Fin 6 → PInt := rad2W L0710Cert

theorem L0710W_le : ∀ i, (L0710Cert.wq i).toQ ≤ (L0710W i).toQ := rad2W_le _

theorem L0710W_nonneg : ∀ i, 0 ≤ (L0710Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0710Wq i).toQ := by fin_cases i <;> norm_num [L0710Wq, QR.toQ]
  exact h

theorem L0710Shape : L0710Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0710Hlo : ∀ i, ((L0710Lo i).toQ : ℝ) ≤ ((L0710Cq i).toQ : ℝ) := by
  intro i
  have h : (L0710Lo i).toQ ≤ (L0710Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0710Hhi : ∀ i, ((L0710Cq i).toQ : ℝ) ≤ ((L0710Hi i).toQ : ℝ) := by
  intro i
  have h : (L0710Cq i).toQ ≤ (L0710Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0710Hwlo : ∀ i, ((L0710Cq i).toQ : ℝ) - ((L0710Lo i).toQ : ℝ) ≤ ((L0710Wq i).toQ : ℝ) := by
  intro i
  have h : (L0710Cq i).toQ - (L0710Lo i).toQ ≤ (L0710Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0710Hwhi : ∀ i, ((L0710Hi i).toQ : ℝ) - ((L0710Cq i).toQ : ℝ) ≤ ((L0710Wq i).toQ : ℝ) := by
  intro i
  have h : (L0710Hi i).toQ - (L0710Cq i).toQ ≤ (L0710Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0710Ctx : NLCtx L0710Cert :=
  mkCtx L0710Cert L0710Hlo L0710Hhi L0710Hwlo L0710Hwhi

/-- **The packed terminal accepts `L0710`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0710Term : pCheckTerm L0710W L0710Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0710TermPos : ∀ x ∈ L0710Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0710Ctx) L0710W_le L0710W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0710Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0710Shape pshapes_len)
    L0710Shape hpos hfoldPS L0710Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0710Bank {x : Fin 6 → ℝ} (hx : x ∈ L0710Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0710TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0711 -/

def L0711Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0711Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0711Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0711Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0711Cert : NLICert6 := mkRad2Cert L0711Lo L0711Hi L0711Cq L0711Wq

def L0711W : Fin 6 → PInt := rad2W L0711Cert

theorem L0711W_le : ∀ i, (L0711Cert.wq i).toQ ≤ (L0711W i).toQ := rad2W_le _

theorem L0711W_nonneg : ∀ i, 0 ≤ (L0711Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0711Wq i).toQ := by fin_cases i <;> norm_num [L0711Wq, QR.toQ]
  exact h

theorem L0711Shape : L0711Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0711Hlo : ∀ i, ((L0711Lo i).toQ : ℝ) ≤ ((L0711Cq i).toQ : ℝ) := by
  intro i
  have h : (L0711Lo i).toQ ≤ (L0711Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0711Hhi : ∀ i, ((L0711Cq i).toQ : ℝ) ≤ ((L0711Hi i).toQ : ℝ) := by
  intro i
  have h : (L0711Cq i).toQ ≤ (L0711Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0711Hwlo : ∀ i, ((L0711Cq i).toQ : ℝ) - ((L0711Lo i).toQ : ℝ) ≤ ((L0711Wq i).toQ : ℝ) := by
  intro i
  have h : (L0711Cq i).toQ - (L0711Lo i).toQ ≤ (L0711Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0711Hwhi : ∀ i, ((L0711Hi i).toQ : ℝ) - ((L0711Cq i).toQ : ℝ) ≤ ((L0711Wq i).toQ : ℝ) := by
  intro i
  have h : (L0711Hi i).toQ - (L0711Cq i).toQ ≤ (L0711Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0711Ctx : NLCtx L0711Cert :=
  mkCtx L0711Cert L0711Hlo L0711Hhi L0711Hwlo L0711Hwhi

/-- **The packed terminal accepts `L0711`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0711Term : pCheckTerm L0711W L0711Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0711TermPos : ∀ x ∈ L0711Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0711Ctx) L0711W_le L0711W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0711Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0711Shape pshapes_len)
    L0711Shape hpos hfoldPS L0711Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0711Bank {x : Fin 6 → ℝ} (hx : x ∈ L0711Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0711TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0712 -/

def L0712Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0712Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0712Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0712Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0712Cert : NLICert6 := mkRad2Cert L0712Lo L0712Hi L0712Cq L0712Wq

def L0712W : Fin 6 → PInt := rad2W L0712Cert

theorem L0712W_le : ∀ i, (L0712Cert.wq i).toQ ≤ (L0712W i).toQ := rad2W_le _

theorem L0712W_nonneg : ∀ i, 0 ≤ (L0712Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0712Wq i).toQ := by fin_cases i <;> norm_num [L0712Wq, QR.toQ]
  exact h

theorem L0712Shape : L0712Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0712Hlo : ∀ i, ((L0712Lo i).toQ : ℝ) ≤ ((L0712Cq i).toQ : ℝ) := by
  intro i
  have h : (L0712Lo i).toQ ≤ (L0712Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0712Hhi : ∀ i, ((L0712Cq i).toQ : ℝ) ≤ ((L0712Hi i).toQ : ℝ) := by
  intro i
  have h : (L0712Cq i).toQ ≤ (L0712Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0712Hwlo : ∀ i, ((L0712Cq i).toQ : ℝ) - ((L0712Lo i).toQ : ℝ) ≤ ((L0712Wq i).toQ : ℝ) := by
  intro i
  have h : (L0712Cq i).toQ - (L0712Lo i).toQ ≤ (L0712Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0712Hwhi : ∀ i, ((L0712Hi i).toQ : ℝ) - ((L0712Cq i).toQ : ℝ) ≤ ((L0712Wq i).toQ : ℝ) := by
  intro i
  have h : (L0712Hi i).toQ - (L0712Cq i).toQ ≤ (L0712Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0712Ctx : NLCtx L0712Cert :=
  mkCtx L0712Cert L0712Hlo L0712Hhi L0712Hwlo L0712Hwhi

/-- **The packed terminal accepts `L0712`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0712Term : pCheckTerm L0712W L0712Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0712TermPos : ∀ x ∈ L0712Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0712Ctx) L0712W_le L0712W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0712Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0712Shape pshapes_len)
    L0712Shape hpos hfoldPS L0712Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0712Bank {x : Fin 6 → ℝ} (hx : x ∈ L0712Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0712TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0713 -/

def L0713Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0713Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0713Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0713Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0713Cert : NLICert6 := mkRad2Cert L0713Lo L0713Hi L0713Cq L0713Wq

def L0713W : Fin 6 → PInt := rad2W L0713Cert

theorem L0713W_le : ∀ i, (L0713Cert.wq i).toQ ≤ (L0713W i).toQ := rad2W_le _

theorem L0713W_nonneg : ∀ i, 0 ≤ (L0713Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0713Wq i).toQ := by fin_cases i <;> norm_num [L0713Wq, QR.toQ]
  exact h

theorem L0713Shape : L0713Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0713Hlo : ∀ i, ((L0713Lo i).toQ : ℝ) ≤ ((L0713Cq i).toQ : ℝ) := by
  intro i
  have h : (L0713Lo i).toQ ≤ (L0713Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0713Hhi : ∀ i, ((L0713Cq i).toQ : ℝ) ≤ ((L0713Hi i).toQ : ℝ) := by
  intro i
  have h : (L0713Cq i).toQ ≤ (L0713Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0713Hwlo : ∀ i, ((L0713Cq i).toQ : ℝ) - ((L0713Lo i).toQ : ℝ) ≤ ((L0713Wq i).toQ : ℝ) := by
  intro i
  have h : (L0713Cq i).toQ - (L0713Lo i).toQ ≤ (L0713Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0713Hwhi : ∀ i, ((L0713Hi i).toQ : ℝ) - ((L0713Cq i).toQ : ℝ) ≤ ((L0713Wq i).toQ : ℝ) := by
  intro i
  have h : (L0713Hi i).toQ - (L0713Cq i).toQ ≤ (L0713Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0713Ctx : NLCtx L0713Cert :=
  mkCtx L0713Cert L0713Hlo L0713Hhi L0713Hwlo L0713Hwhi

/-- **The packed terminal accepts `L0713`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0713Term : pCheckTerm L0713W L0713Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0713TermPos : ∀ x ∈ L0713Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0713Ctx) L0713W_le L0713W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0713Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0713Shape pshapes_len)
    L0713Shape hpos hfoldPS L0713Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0713Bank {x : Fin 6 → ℝ} (hx : x ∈ L0713Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0713TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0714 -/

def L0714Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0714Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0714Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0714Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0714Cert : NLICert6 := mkRad2Cert L0714Lo L0714Hi L0714Cq L0714Wq

def L0714W : Fin 6 → PInt := rad2W L0714Cert

theorem L0714W_le : ∀ i, (L0714Cert.wq i).toQ ≤ (L0714W i).toQ := rad2W_le _

theorem L0714W_nonneg : ∀ i, 0 ≤ (L0714Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0714Wq i).toQ := by fin_cases i <;> norm_num [L0714Wq, QR.toQ]
  exact h

theorem L0714Shape : L0714Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0714Hlo : ∀ i, ((L0714Lo i).toQ : ℝ) ≤ ((L0714Cq i).toQ : ℝ) := by
  intro i
  have h : (L0714Lo i).toQ ≤ (L0714Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0714Hhi : ∀ i, ((L0714Cq i).toQ : ℝ) ≤ ((L0714Hi i).toQ : ℝ) := by
  intro i
  have h : (L0714Cq i).toQ ≤ (L0714Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0714Hwlo : ∀ i, ((L0714Cq i).toQ : ℝ) - ((L0714Lo i).toQ : ℝ) ≤ ((L0714Wq i).toQ : ℝ) := by
  intro i
  have h : (L0714Cq i).toQ - (L0714Lo i).toQ ≤ (L0714Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0714Hwhi : ∀ i, ((L0714Hi i).toQ : ℝ) - ((L0714Cq i).toQ : ℝ) ≤ ((L0714Wq i).toQ : ℝ) := by
  intro i
  have h : (L0714Hi i).toQ - (L0714Cq i).toQ ≤ (L0714Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0714Ctx : NLCtx L0714Cert :=
  mkCtx L0714Cert L0714Hlo L0714Hhi L0714Hwlo L0714Hwhi

/-- **The packed terminal accepts `L0714`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0714Term : pCheckTerm L0714W L0714Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0714TermPos : ∀ x ∈ L0714Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0714Ctx) L0714W_le L0714W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0714Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0714Shape pshapes_len)
    L0714Shape hpos hfoldPS L0714Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0714Bank {x : Fin 6 → ℝ} (hx : x ∈ L0714Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0714TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0715 -/

def L0715Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0715Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0715Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0715Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0715Cert : NLICert6 := mkRad2Cert L0715Lo L0715Hi L0715Cq L0715Wq

def L0715W : Fin 6 → PInt := rad2W L0715Cert

theorem L0715W_le : ∀ i, (L0715Cert.wq i).toQ ≤ (L0715W i).toQ := rad2W_le _

theorem L0715W_nonneg : ∀ i, 0 ≤ (L0715Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0715Wq i).toQ := by fin_cases i <;> norm_num [L0715Wq, QR.toQ]
  exact h

theorem L0715Shape : L0715Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0715Hlo : ∀ i, ((L0715Lo i).toQ : ℝ) ≤ ((L0715Cq i).toQ : ℝ) := by
  intro i
  have h : (L0715Lo i).toQ ≤ (L0715Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0715Hhi : ∀ i, ((L0715Cq i).toQ : ℝ) ≤ ((L0715Hi i).toQ : ℝ) := by
  intro i
  have h : (L0715Cq i).toQ ≤ (L0715Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0715Hwlo : ∀ i, ((L0715Cq i).toQ : ℝ) - ((L0715Lo i).toQ : ℝ) ≤ ((L0715Wq i).toQ : ℝ) := by
  intro i
  have h : (L0715Cq i).toQ - (L0715Lo i).toQ ≤ (L0715Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0715Hwhi : ∀ i, ((L0715Hi i).toQ : ℝ) - ((L0715Cq i).toQ : ℝ) ≤ ((L0715Wq i).toQ : ℝ) := by
  intro i
  have h : (L0715Hi i).toQ - (L0715Cq i).toQ ≤ (L0715Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0715Ctx : NLCtx L0715Cert :=
  mkCtx L0715Cert L0715Hlo L0715Hhi L0715Hwlo L0715Hwhi

/-- **The packed terminal accepts `L0715`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0715Term : pCheckTerm L0715W L0715Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0715TermPos : ∀ x ∈ L0715Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0715Ctx) L0715W_le L0715W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0715Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0715Shape pshapes_len)
    L0715Shape hpos hfoldPS L0715Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0715Bank {x : Fin 6 → ℝ} (hx : x ∈ L0715Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0715TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0716 -/

def L0716Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0716Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0716Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0716Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0716Cert : NLICert6 := mkRad2Cert L0716Lo L0716Hi L0716Cq L0716Wq

def L0716W : Fin 6 → PInt := rad2W L0716Cert

theorem L0716W_le : ∀ i, (L0716Cert.wq i).toQ ≤ (L0716W i).toQ := rad2W_le _

theorem L0716W_nonneg : ∀ i, 0 ≤ (L0716Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0716Wq i).toQ := by fin_cases i <;> norm_num [L0716Wq, QR.toQ]
  exact h

theorem L0716Shape : L0716Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0716Hlo : ∀ i, ((L0716Lo i).toQ : ℝ) ≤ ((L0716Cq i).toQ : ℝ) := by
  intro i
  have h : (L0716Lo i).toQ ≤ (L0716Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0716Hhi : ∀ i, ((L0716Cq i).toQ : ℝ) ≤ ((L0716Hi i).toQ : ℝ) := by
  intro i
  have h : (L0716Cq i).toQ ≤ (L0716Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0716Hwlo : ∀ i, ((L0716Cq i).toQ : ℝ) - ((L0716Lo i).toQ : ℝ) ≤ ((L0716Wq i).toQ : ℝ) := by
  intro i
  have h : (L0716Cq i).toQ - (L0716Lo i).toQ ≤ (L0716Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0716Hwhi : ∀ i, ((L0716Hi i).toQ : ℝ) - ((L0716Cq i).toQ : ℝ) ≤ ((L0716Wq i).toQ : ℝ) := by
  intro i
  have h : (L0716Hi i).toQ - (L0716Cq i).toQ ≤ (L0716Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0716Ctx : NLCtx L0716Cert :=
  mkCtx L0716Cert L0716Hlo L0716Hhi L0716Hwlo L0716Hwhi

/-- **The packed terminal accepts `L0716`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0716Term : pCheckTerm L0716W L0716Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0716TermPos : ∀ x ∈ L0716Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0716Ctx) L0716W_le L0716W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0716Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0716Shape pshapes_len)
    L0716Shape hpos hfoldPS L0716Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0716Bank {x : Fin 6 → ℝ} (hx : x ∈ L0716Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0716TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0717 -/

def L0717Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0717Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0717Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0717Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0717Cert : NLICert6 := mkRad2Cert L0717Lo L0717Hi L0717Cq L0717Wq

def L0717W : Fin 6 → PInt := rad2W L0717Cert

theorem L0717W_le : ∀ i, (L0717Cert.wq i).toQ ≤ (L0717W i).toQ := rad2W_le _

theorem L0717W_nonneg : ∀ i, 0 ≤ (L0717Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0717Wq i).toQ := by fin_cases i <;> norm_num [L0717Wq, QR.toQ]
  exact h

theorem L0717Shape : L0717Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0717Hlo : ∀ i, ((L0717Lo i).toQ : ℝ) ≤ ((L0717Cq i).toQ : ℝ) := by
  intro i
  have h : (L0717Lo i).toQ ≤ (L0717Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0717Hhi : ∀ i, ((L0717Cq i).toQ : ℝ) ≤ ((L0717Hi i).toQ : ℝ) := by
  intro i
  have h : (L0717Cq i).toQ ≤ (L0717Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0717Hwlo : ∀ i, ((L0717Cq i).toQ : ℝ) - ((L0717Lo i).toQ : ℝ) ≤ ((L0717Wq i).toQ : ℝ) := by
  intro i
  have h : (L0717Cq i).toQ - (L0717Lo i).toQ ≤ (L0717Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0717Hwhi : ∀ i, ((L0717Hi i).toQ : ℝ) - ((L0717Cq i).toQ : ℝ) ≤ ((L0717Wq i).toQ : ℝ) := by
  intro i
  have h : (L0717Hi i).toQ - (L0717Cq i).toQ ≤ (L0717Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0717Ctx : NLCtx L0717Cert :=
  mkCtx L0717Cert L0717Hlo L0717Hhi L0717Hwlo L0717Hwhi

/-- **The packed terminal accepts `L0717`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0717Term : pCheckTerm L0717W L0717Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0717TermPos : ∀ x ∈ L0717Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0717Ctx) L0717W_le L0717W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0717Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0717Shape pshapes_len)
    L0717Shape hpos hfoldPS L0717Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0717Bank {x : Fin 6 → ℝ} (hx : x ∈ L0717Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0717TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0718 -/

def L0718Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0718Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0718Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0718Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0718Cert : NLICert6 := mkRad2Cert L0718Lo L0718Hi L0718Cq L0718Wq

def L0718W : Fin 6 → PInt := rad2W L0718Cert

theorem L0718W_le : ∀ i, (L0718Cert.wq i).toQ ≤ (L0718W i).toQ := rad2W_le _

theorem L0718W_nonneg : ∀ i, 0 ≤ (L0718Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0718Wq i).toQ := by fin_cases i <;> norm_num [L0718Wq, QR.toQ]
  exact h

theorem L0718Shape : L0718Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0718Hlo : ∀ i, ((L0718Lo i).toQ : ℝ) ≤ ((L0718Cq i).toQ : ℝ) := by
  intro i
  have h : (L0718Lo i).toQ ≤ (L0718Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0718Hhi : ∀ i, ((L0718Cq i).toQ : ℝ) ≤ ((L0718Hi i).toQ : ℝ) := by
  intro i
  have h : (L0718Cq i).toQ ≤ (L0718Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0718Hwlo : ∀ i, ((L0718Cq i).toQ : ℝ) - ((L0718Lo i).toQ : ℝ) ≤ ((L0718Wq i).toQ : ℝ) := by
  intro i
  have h : (L0718Cq i).toQ - (L0718Lo i).toQ ≤ (L0718Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0718Hwhi : ∀ i, ((L0718Hi i).toQ : ℝ) - ((L0718Cq i).toQ : ℝ) ≤ ((L0718Wq i).toQ : ℝ) := by
  intro i
  have h : (L0718Hi i).toQ - (L0718Cq i).toQ ≤ (L0718Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0718Ctx : NLCtx L0718Cert :=
  mkCtx L0718Cert L0718Hlo L0718Hhi L0718Hwlo L0718Hwhi

/-- **The packed terminal accepts `L0718`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0718Term : pCheckTerm L0718W L0718Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0718TermPos : ∀ x ∈ L0718Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0718Ctx) L0718W_le L0718W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0718Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0718Shape pshapes_len)
    L0718Shape hpos hfoldPS L0718Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0718Bank {x : Fin 6 → ℝ} (hx : x ∈ L0718Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0718TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0719 -/

def L0719Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0719Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0719Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0719Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0719Cert : NLICert6 := mkRad2Cert L0719Lo L0719Hi L0719Cq L0719Wq

def L0719W : Fin 6 → PInt := rad2W L0719Cert

theorem L0719W_le : ∀ i, (L0719Cert.wq i).toQ ≤ (L0719W i).toQ := rad2W_le _

theorem L0719W_nonneg : ∀ i, 0 ≤ (L0719Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0719Wq i).toQ := by fin_cases i <;> norm_num [L0719Wq, QR.toQ]
  exact h

theorem L0719Shape : L0719Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0719Hlo : ∀ i, ((L0719Lo i).toQ : ℝ) ≤ ((L0719Cq i).toQ : ℝ) := by
  intro i
  have h : (L0719Lo i).toQ ≤ (L0719Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0719Hhi : ∀ i, ((L0719Cq i).toQ : ℝ) ≤ ((L0719Hi i).toQ : ℝ) := by
  intro i
  have h : (L0719Cq i).toQ ≤ (L0719Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0719Hwlo : ∀ i, ((L0719Cq i).toQ : ℝ) - ((L0719Lo i).toQ : ℝ) ≤ ((L0719Wq i).toQ : ℝ) := by
  intro i
  have h : (L0719Cq i).toQ - (L0719Lo i).toQ ≤ (L0719Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0719Hwhi : ∀ i, ((L0719Hi i).toQ : ℝ) - ((L0719Cq i).toQ : ℝ) ≤ ((L0719Wq i).toQ : ℝ) := by
  intro i
  have h : (L0719Hi i).toQ - (L0719Cq i).toQ ≤ (L0719Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0719Ctx : NLCtx L0719Cert :=
  mkCtx L0719Cert L0719Hlo L0719Hhi L0719Hwlo L0719Hwhi

/-- **The packed terminal accepts `L0719`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0719Term : pCheckTerm L0719W L0719Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0719TermPos : ∀ x ∈ L0719Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0719Ctx) L0719W_le L0719W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0719Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0719Shape pshapes_len)
    L0719Shape hpos hfoldPS L0719Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0719Bank {x : Fin 6 → ℝ} (hx : x ∈ L0719Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0719TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
