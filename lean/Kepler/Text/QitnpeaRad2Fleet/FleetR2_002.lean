/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_002 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0032 -/

def L0032Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0032Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0032Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0032Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0032Cert : NLICert6 := mkRad2Cert L0032Lo L0032Hi L0032Cq L0032Wq

def L0032W : Fin 6 → PInt := rad2W L0032Cert

theorem L0032W_le : ∀ i, (L0032Cert.wq i).toQ ≤ (L0032W i).toQ := rad2W_le _

theorem L0032W_nonneg : ∀ i, 0 ≤ (L0032Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0032Wq i).toQ := by fin_cases i <;> norm_num [L0032Wq, QR.toQ]
  exact h

theorem L0032Shape : L0032Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0032Hlo : ∀ i, ((L0032Lo i).toQ : ℝ) ≤ ((L0032Cq i).toQ : ℝ) := by
  intro i
  have h : (L0032Lo i).toQ ≤ (L0032Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0032Hhi : ∀ i, ((L0032Cq i).toQ : ℝ) ≤ ((L0032Hi i).toQ : ℝ) := by
  intro i
  have h : (L0032Cq i).toQ ≤ (L0032Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0032Hwlo : ∀ i, ((L0032Cq i).toQ : ℝ) - ((L0032Lo i).toQ : ℝ) ≤ ((L0032Wq i).toQ : ℝ) := by
  intro i
  have h : (L0032Cq i).toQ - (L0032Lo i).toQ ≤ (L0032Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0032Hwhi : ∀ i, ((L0032Hi i).toQ : ℝ) - ((L0032Cq i).toQ : ℝ) ≤ ((L0032Wq i).toQ : ℝ) := by
  intro i
  have h : (L0032Hi i).toQ - (L0032Cq i).toQ ≤ (L0032Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0032Ctx : NLCtx L0032Cert :=
  mkCtx L0032Cert L0032Hlo L0032Hhi L0032Hwlo L0032Hwhi

/-- **The packed terminal accepts `L0032`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0032Term : pCheckTerm L0032W L0032Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0032TermPos : ∀ x ∈ L0032Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0032Ctx) L0032W_le L0032W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0032Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0032Shape pshapes_len)
    L0032Shape hpos hfoldPS L0032Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0032Bank {x : Fin 6 → ℝ} (hx : x ∈ L0032Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0032TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0033 -/

def L0033Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0033Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0033Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0033Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0033Cert : NLICert6 := mkRad2Cert L0033Lo L0033Hi L0033Cq L0033Wq

def L0033W : Fin 6 → PInt := rad2W L0033Cert

theorem L0033W_le : ∀ i, (L0033Cert.wq i).toQ ≤ (L0033W i).toQ := rad2W_le _

theorem L0033W_nonneg : ∀ i, 0 ≤ (L0033Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0033Wq i).toQ := by fin_cases i <;> norm_num [L0033Wq, QR.toQ]
  exact h

theorem L0033Shape : L0033Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0033Hlo : ∀ i, ((L0033Lo i).toQ : ℝ) ≤ ((L0033Cq i).toQ : ℝ) := by
  intro i
  have h : (L0033Lo i).toQ ≤ (L0033Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0033Hhi : ∀ i, ((L0033Cq i).toQ : ℝ) ≤ ((L0033Hi i).toQ : ℝ) := by
  intro i
  have h : (L0033Cq i).toQ ≤ (L0033Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0033Hwlo : ∀ i, ((L0033Cq i).toQ : ℝ) - ((L0033Lo i).toQ : ℝ) ≤ ((L0033Wq i).toQ : ℝ) := by
  intro i
  have h : (L0033Cq i).toQ - (L0033Lo i).toQ ≤ (L0033Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0033Hwhi : ∀ i, ((L0033Hi i).toQ : ℝ) - ((L0033Cq i).toQ : ℝ) ≤ ((L0033Wq i).toQ : ℝ) := by
  intro i
  have h : (L0033Hi i).toQ - (L0033Cq i).toQ ≤ (L0033Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0033Ctx : NLCtx L0033Cert :=
  mkCtx L0033Cert L0033Hlo L0033Hhi L0033Hwlo L0033Hwhi

/-- **The packed terminal accepts `L0033`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0033Term : pCheckTerm L0033W L0033Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0033TermPos : ∀ x ∈ L0033Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0033Ctx) L0033W_le L0033W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0033Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0033Shape pshapes_len)
    L0033Shape hpos hfoldPS L0033Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0033Bank {x : Fin 6 → ℝ} (hx : x ∈ L0033Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0033TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0034 -/

def L0034Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0034Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0034Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0034Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0034Cert : NLICert6 := mkRad2Cert L0034Lo L0034Hi L0034Cq L0034Wq

def L0034W : Fin 6 → PInt := rad2W L0034Cert

theorem L0034W_le : ∀ i, (L0034Cert.wq i).toQ ≤ (L0034W i).toQ := rad2W_le _

theorem L0034W_nonneg : ∀ i, 0 ≤ (L0034Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0034Wq i).toQ := by fin_cases i <;> norm_num [L0034Wq, QR.toQ]
  exact h

theorem L0034Shape : L0034Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0034Hlo : ∀ i, ((L0034Lo i).toQ : ℝ) ≤ ((L0034Cq i).toQ : ℝ) := by
  intro i
  have h : (L0034Lo i).toQ ≤ (L0034Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0034Hhi : ∀ i, ((L0034Cq i).toQ : ℝ) ≤ ((L0034Hi i).toQ : ℝ) := by
  intro i
  have h : (L0034Cq i).toQ ≤ (L0034Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0034Hwlo : ∀ i, ((L0034Cq i).toQ : ℝ) - ((L0034Lo i).toQ : ℝ) ≤ ((L0034Wq i).toQ : ℝ) := by
  intro i
  have h : (L0034Cq i).toQ - (L0034Lo i).toQ ≤ (L0034Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0034Hwhi : ∀ i, ((L0034Hi i).toQ : ℝ) - ((L0034Cq i).toQ : ℝ) ≤ ((L0034Wq i).toQ : ℝ) := by
  intro i
  have h : (L0034Hi i).toQ - (L0034Cq i).toQ ≤ (L0034Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0034Ctx : NLCtx L0034Cert :=
  mkCtx L0034Cert L0034Hlo L0034Hhi L0034Hwlo L0034Hwhi

/-- **The packed terminal accepts `L0034`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0034Term : pCheckTerm L0034W L0034Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0034TermPos : ∀ x ∈ L0034Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0034Ctx) L0034W_le L0034W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0034Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0034Shape pshapes_len)
    L0034Shape hpos hfoldPS L0034Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0034Bank {x : Fin 6 → ℝ} (hx : x ∈ L0034Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0034TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0035 -/

def L0035Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0035Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0035Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0035Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0035Cert : NLICert6 := mkRad2Cert L0035Lo L0035Hi L0035Cq L0035Wq

def L0035W : Fin 6 → PInt := rad2W L0035Cert

theorem L0035W_le : ∀ i, (L0035Cert.wq i).toQ ≤ (L0035W i).toQ := rad2W_le _

theorem L0035W_nonneg : ∀ i, 0 ≤ (L0035Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0035Wq i).toQ := by fin_cases i <;> norm_num [L0035Wq, QR.toQ]
  exact h

theorem L0035Shape : L0035Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0035Hlo : ∀ i, ((L0035Lo i).toQ : ℝ) ≤ ((L0035Cq i).toQ : ℝ) := by
  intro i
  have h : (L0035Lo i).toQ ≤ (L0035Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0035Hhi : ∀ i, ((L0035Cq i).toQ : ℝ) ≤ ((L0035Hi i).toQ : ℝ) := by
  intro i
  have h : (L0035Cq i).toQ ≤ (L0035Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0035Hwlo : ∀ i, ((L0035Cq i).toQ : ℝ) - ((L0035Lo i).toQ : ℝ) ≤ ((L0035Wq i).toQ : ℝ) := by
  intro i
  have h : (L0035Cq i).toQ - (L0035Lo i).toQ ≤ (L0035Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0035Hwhi : ∀ i, ((L0035Hi i).toQ : ℝ) - ((L0035Cq i).toQ : ℝ) ≤ ((L0035Wq i).toQ : ℝ) := by
  intro i
  have h : (L0035Hi i).toQ - (L0035Cq i).toQ ≤ (L0035Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0035Ctx : NLCtx L0035Cert :=
  mkCtx L0035Cert L0035Hlo L0035Hhi L0035Hwlo L0035Hwhi

/-- **The packed terminal accepts `L0035`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0035Term : pCheckTerm L0035W L0035Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0035TermPos : ∀ x ∈ L0035Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0035Ctx) L0035W_le L0035W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0035Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0035Shape pshapes_len)
    L0035Shape hpos hfoldPS L0035Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0035Bank {x : Fin 6 → ℝ} (hx : x ∈ L0035Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0035TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0036 -/

def L0036Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0036Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0036Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0036Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0036Cert : NLICert6 := mkRad2Cert L0036Lo L0036Hi L0036Cq L0036Wq

def L0036W : Fin 6 → PInt := rad2W L0036Cert

theorem L0036W_le : ∀ i, (L0036Cert.wq i).toQ ≤ (L0036W i).toQ := rad2W_le _

theorem L0036W_nonneg : ∀ i, 0 ≤ (L0036Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0036Wq i).toQ := by fin_cases i <;> norm_num [L0036Wq, QR.toQ]
  exact h

theorem L0036Shape : L0036Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0036Hlo : ∀ i, ((L0036Lo i).toQ : ℝ) ≤ ((L0036Cq i).toQ : ℝ) := by
  intro i
  have h : (L0036Lo i).toQ ≤ (L0036Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0036Hhi : ∀ i, ((L0036Cq i).toQ : ℝ) ≤ ((L0036Hi i).toQ : ℝ) := by
  intro i
  have h : (L0036Cq i).toQ ≤ (L0036Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0036Hwlo : ∀ i, ((L0036Cq i).toQ : ℝ) - ((L0036Lo i).toQ : ℝ) ≤ ((L0036Wq i).toQ : ℝ) := by
  intro i
  have h : (L0036Cq i).toQ - (L0036Lo i).toQ ≤ (L0036Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0036Hwhi : ∀ i, ((L0036Hi i).toQ : ℝ) - ((L0036Cq i).toQ : ℝ) ≤ ((L0036Wq i).toQ : ℝ) := by
  intro i
  have h : (L0036Hi i).toQ - (L0036Cq i).toQ ≤ (L0036Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0036Ctx : NLCtx L0036Cert :=
  mkCtx L0036Cert L0036Hlo L0036Hhi L0036Hwlo L0036Hwhi

/-- **The packed terminal accepts `L0036`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0036Term : pCheckTerm L0036W L0036Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0036TermPos : ∀ x ∈ L0036Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0036Ctx) L0036W_le L0036W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0036Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0036Shape pshapes_len)
    L0036Shape hpos hfoldPS L0036Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0036Bank {x : Fin 6 → ℝ} (hx : x ∈ L0036Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0036TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0037 -/

def L0037Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(208691 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0037Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0037Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(420279 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0037Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0037Cert : NLICert6 := mkRad2Cert L0037Lo L0037Hi L0037Cq L0037Wq

def L0037W : Fin 6 → PInt := rad2W L0037Cert

theorem L0037W_le : ∀ i, (L0037Cert.wq i).toQ ≤ (L0037W i).toQ := rad2W_le _

theorem L0037W_nonneg : ∀ i, 0 ≤ (L0037Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0037Wq i).toQ := by fin_cases i <;> norm_num [L0037Wq, QR.toQ]
  exact h

theorem L0037Shape : L0037Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0037Hlo : ∀ i, ((L0037Lo i).toQ : ℝ) ≤ ((L0037Cq i).toQ : ℝ) := by
  intro i
  have h : (L0037Lo i).toQ ≤ (L0037Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0037Hhi : ∀ i, ((L0037Cq i).toQ : ℝ) ≤ ((L0037Hi i).toQ : ℝ) := by
  intro i
  have h : (L0037Cq i).toQ ≤ (L0037Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0037Hwlo : ∀ i, ((L0037Cq i).toQ : ℝ) - ((L0037Lo i).toQ : ℝ) ≤ ((L0037Wq i).toQ : ℝ) := by
  intro i
  have h : (L0037Cq i).toQ - (L0037Lo i).toQ ≤ (L0037Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0037Hwhi : ∀ i, ((L0037Hi i).toQ : ℝ) - ((L0037Cq i).toQ : ℝ) ≤ ((L0037Wq i).toQ : ℝ) := by
  intro i
  have h : (L0037Hi i).toQ - (L0037Cq i).toQ ≤ (L0037Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0037Ctx : NLCtx L0037Cert :=
  mkCtx L0037Cert L0037Hlo L0037Hhi L0037Hwlo L0037Hwhi

/-- **The packed terminal accepts `L0037`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0037Term : pCheckTerm L0037W L0037Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0037TermPos : ∀ x ∈ L0037Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0037Ctx) L0037W_le L0037W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0037Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0037Shape pshapes_len)
    L0037Shape hpos hfoldPS L0037Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0037Bank {x : Fin 6 → ℝ} (hx : x ∈ L0037Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0037TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0038 -/

def L0038Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0038Hi : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0038Cq : Fin 6 → QR := ![⟨(16141 : Int), 6399⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0038Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0038Cert : NLICert6 := mkRad2Cert L0038Lo L0038Hi L0038Cq L0038Wq

def L0038W : Fin 6 → PInt := rad2W L0038Cert

theorem L0038W_le : ∀ i, (L0038Cert.wq i).toQ ≤ (L0038W i).toQ := rad2W_le _

theorem L0038W_nonneg : ∀ i, 0 ≤ (L0038Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0038Wq i).toQ := by fin_cases i <;> norm_num [L0038Wq, QR.toQ]
  exact h

theorem L0038Shape : L0038Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0038Hlo : ∀ i, ((L0038Lo i).toQ : ℝ) ≤ ((L0038Cq i).toQ : ℝ) := by
  intro i
  have h : (L0038Lo i).toQ ≤ (L0038Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0038Hhi : ∀ i, ((L0038Cq i).toQ : ℝ) ≤ ((L0038Hi i).toQ : ℝ) := by
  intro i
  have h : (L0038Cq i).toQ ≤ (L0038Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0038Hwlo : ∀ i, ((L0038Cq i).toQ : ℝ) - ((L0038Lo i).toQ : ℝ) ≤ ((L0038Wq i).toQ : ℝ) := by
  intro i
  have h : (L0038Cq i).toQ - (L0038Lo i).toQ ≤ (L0038Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0038Hwhi : ∀ i, ((L0038Hi i).toQ : ℝ) - ((L0038Cq i).toQ : ℝ) ≤ ((L0038Wq i).toQ : ℝ) := by
  intro i
  have h : (L0038Hi i).toQ - (L0038Cq i).toQ ≤ (L0038Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0038Ctx : NLCtx L0038Cert :=
  mkCtx L0038Cert L0038Hlo L0038Hhi L0038Hwlo L0038Hwhi

/-- **The packed terminal accepts `L0038`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0038Term : pCheckTerm L0038W L0038Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0038TermPos : ∀ x ∈ L0038Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0038Ctx) L0038W_le L0038W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0038Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0038Shape pshapes_len)
    L0038Shape hpos hfoldPS L0038Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0038Bank {x : Fin 6 → ℝ} (hx : x ∈ L0038Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0038TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0039 -/

def L0039Lo : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0039Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0039Cq : Fin 6 → QR := ![⟨(407271 : Int), 159999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0039Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0039Cert : NLICert6 := mkRad2Cert L0039Lo L0039Hi L0039Cq L0039Wq

def L0039W : Fin 6 → PInt := rad2W L0039Cert

theorem L0039W_le : ∀ i, (L0039Cert.wq i).toQ ≤ (L0039W i).toQ := rad2W_le _

theorem L0039W_nonneg : ∀ i, 0 ≤ (L0039Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0039Wq i).toQ := by fin_cases i <;> norm_num [L0039Wq, QR.toQ]
  exact h

theorem L0039Shape : L0039Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0039Hlo : ∀ i, ((L0039Lo i).toQ : ℝ) ≤ ((L0039Cq i).toQ : ℝ) := by
  intro i
  have h : (L0039Lo i).toQ ≤ (L0039Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0039Hhi : ∀ i, ((L0039Cq i).toQ : ℝ) ≤ ((L0039Hi i).toQ : ℝ) := by
  intro i
  have h : (L0039Cq i).toQ ≤ (L0039Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0039Hwlo : ∀ i, ((L0039Cq i).toQ : ℝ) - ((L0039Lo i).toQ : ℝ) ≤ ((L0039Wq i).toQ : ℝ) := by
  intro i
  have h : (L0039Cq i).toQ - (L0039Lo i).toQ ≤ (L0039Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0039Hwhi : ∀ i, ((L0039Hi i).toQ : ℝ) - ((L0039Cq i).toQ : ℝ) ≤ ((L0039Wq i).toQ : ℝ) := by
  intro i
  have h : (L0039Hi i).toQ - (L0039Cq i).toQ ≤ (L0039Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0039Ctx : NLCtx L0039Cert :=
  mkCtx L0039Cert L0039Hlo L0039Hhi L0039Hwlo L0039Hwhi

/-- **The packed terminal accepts `L0039`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0039Term : pCheckTerm L0039W L0039Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0039TermPos : ∀ x ∈ L0039Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0039Ctx) L0039W_le L0039W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0039Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0039Shape pshapes_len)
    L0039Shape hpos hfoldPS L0039Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0039Bank {x : Fin 6 → ℝ} (hx : x ∈ L0039Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0039TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0040 -/

def L0040Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0040Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0040Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0040Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0040Cert : NLICert6 := mkRad2Cert L0040Lo L0040Hi L0040Cq L0040Wq

def L0040W : Fin 6 → PInt := rad2W L0040Cert

theorem L0040W_le : ∀ i, (L0040Cert.wq i).toQ ≤ (L0040W i).toQ := rad2W_le _

theorem L0040W_nonneg : ∀ i, 0 ≤ (L0040Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0040Wq i).toQ := by fin_cases i <;> norm_num [L0040Wq, QR.toQ]
  exact h

theorem L0040Shape : L0040Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0040Hlo : ∀ i, ((L0040Lo i).toQ : ℝ) ≤ ((L0040Cq i).toQ : ℝ) := by
  intro i
  have h : (L0040Lo i).toQ ≤ (L0040Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0040Hhi : ∀ i, ((L0040Cq i).toQ : ℝ) ≤ ((L0040Hi i).toQ : ℝ) := by
  intro i
  have h : (L0040Cq i).toQ ≤ (L0040Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0040Hwlo : ∀ i, ((L0040Cq i).toQ : ℝ) - ((L0040Lo i).toQ : ℝ) ≤ ((L0040Wq i).toQ : ℝ) := by
  intro i
  have h : (L0040Cq i).toQ - (L0040Lo i).toQ ≤ (L0040Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0040Hwhi : ∀ i, ((L0040Hi i).toQ : ℝ) - ((L0040Cq i).toQ : ℝ) ≤ ((L0040Wq i).toQ : ℝ) := by
  intro i
  have h : (L0040Hi i).toQ - (L0040Cq i).toQ ≤ (L0040Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0040Ctx : NLCtx L0040Cert :=
  mkCtx L0040Cert L0040Hlo L0040Hhi L0040Hwlo L0040Hwhi

/-- **The packed terminal accepts `L0040`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0040Term : pCheckTerm L0040W L0040Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0040TermPos : ∀ x ∈ L0040Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0040Ctx) L0040W_le L0040W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0040Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0040Shape pshapes_len)
    L0040Shape hpos hfoldPS L0040Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0040Bank {x : Fin 6 → ℝ} (hx : x ∈ L0040Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0040TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0041 -/

def L0041Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0041Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0041Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0041Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0041Cert : NLICert6 := mkRad2Cert L0041Lo L0041Hi L0041Cq L0041Wq

def L0041W : Fin 6 → PInt := rad2W L0041Cert

theorem L0041W_le : ∀ i, (L0041Cert.wq i).toQ ≤ (L0041W i).toQ := rad2W_le _

theorem L0041W_nonneg : ∀ i, 0 ≤ (L0041Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0041Wq i).toQ := by fin_cases i <;> norm_num [L0041Wq, QR.toQ]
  exact h

theorem L0041Shape : L0041Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0041Hlo : ∀ i, ((L0041Lo i).toQ : ℝ) ≤ ((L0041Cq i).toQ : ℝ) := by
  intro i
  have h : (L0041Lo i).toQ ≤ (L0041Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0041Hhi : ∀ i, ((L0041Cq i).toQ : ℝ) ≤ ((L0041Hi i).toQ : ℝ) := by
  intro i
  have h : (L0041Cq i).toQ ≤ (L0041Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0041Hwlo : ∀ i, ((L0041Cq i).toQ : ℝ) - ((L0041Lo i).toQ : ℝ) ≤ ((L0041Wq i).toQ : ℝ) := by
  intro i
  have h : (L0041Cq i).toQ - (L0041Lo i).toQ ≤ (L0041Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0041Hwhi : ∀ i, ((L0041Hi i).toQ : ℝ) - ((L0041Cq i).toQ : ℝ) ≤ ((L0041Wq i).toQ : ℝ) := by
  intro i
  have h : (L0041Hi i).toQ - (L0041Cq i).toQ ≤ (L0041Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0041Ctx : NLCtx L0041Cert :=
  mkCtx L0041Cert L0041Hlo L0041Hhi L0041Hwlo L0041Hwhi

/-- **The packed terminal accepts `L0041`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0041Term : pCheckTerm L0041W L0041Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0041TermPos : ∀ x ∈ L0041Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0041Ctx) L0041W_le L0041W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0041Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0041Shape pshapes_len)
    L0041Shape hpos hfoldPS L0041Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0041Bank {x : Fin 6 → ℝ} (hx : x ∈ L0041Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0041TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0042 -/

def L0042Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0042Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0042Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0042Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0042Cert : NLICert6 := mkRad2Cert L0042Lo L0042Hi L0042Cq L0042Wq

def L0042W : Fin 6 → PInt := rad2W L0042Cert

theorem L0042W_le : ∀ i, (L0042Cert.wq i).toQ ≤ (L0042W i).toQ := rad2W_le _

theorem L0042W_nonneg : ∀ i, 0 ≤ (L0042Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0042Wq i).toQ := by fin_cases i <;> norm_num [L0042Wq, QR.toQ]
  exact h

theorem L0042Shape : L0042Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0042Hlo : ∀ i, ((L0042Lo i).toQ : ℝ) ≤ ((L0042Cq i).toQ : ℝ) := by
  intro i
  have h : (L0042Lo i).toQ ≤ (L0042Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0042Hhi : ∀ i, ((L0042Cq i).toQ : ℝ) ≤ ((L0042Hi i).toQ : ℝ) := by
  intro i
  have h : (L0042Cq i).toQ ≤ (L0042Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0042Hwlo : ∀ i, ((L0042Cq i).toQ : ℝ) - ((L0042Lo i).toQ : ℝ) ≤ ((L0042Wq i).toQ : ℝ) := by
  intro i
  have h : (L0042Cq i).toQ - (L0042Lo i).toQ ≤ (L0042Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0042Hwhi : ∀ i, ((L0042Hi i).toQ : ℝ) - ((L0042Cq i).toQ : ℝ) ≤ ((L0042Wq i).toQ : ℝ) := by
  intro i
  have h : (L0042Hi i).toQ - (L0042Cq i).toQ ≤ (L0042Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0042Ctx : NLCtx L0042Cert :=
  mkCtx L0042Cert L0042Hlo L0042Hhi L0042Hwlo L0042Hwhi

/-- **The packed terminal accepts `L0042`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0042Term : pCheckTerm L0042W L0042Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0042TermPos : ∀ x ∈ L0042Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0042Ctx) L0042W_le L0042W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0042Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0042Shape pshapes_len)
    L0042Shape hpos hfoldPS L0042Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0042Bank {x : Fin 6 → ℝ} (hx : x ∈ L0042Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0042TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0043 -/

def L0043Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0043Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0043Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0043Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0043Cert : NLICert6 := mkRad2Cert L0043Lo L0043Hi L0043Cq L0043Wq

def L0043W : Fin 6 → PInt := rad2W L0043Cert

theorem L0043W_le : ∀ i, (L0043Cert.wq i).toQ ≤ (L0043W i).toQ := rad2W_le _

theorem L0043W_nonneg : ∀ i, 0 ≤ (L0043Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0043Wq i).toQ := by fin_cases i <;> norm_num [L0043Wq, QR.toQ]
  exact h

theorem L0043Shape : L0043Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0043Hlo : ∀ i, ((L0043Lo i).toQ : ℝ) ≤ ((L0043Cq i).toQ : ℝ) := by
  intro i
  have h : (L0043Lo i).toQ ≤ (L0043Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0043Hhi : ∀ i, ((L0043Cq i).toQ : ℝ) ≤ ((L0043Hi i).toQ : ℝ) := by
  intro i
  have h : (L0043Cq i).toQ ≤ (L0043Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0043Hwlo : ∀ i, ((L0043Cq i).toQ : ℝ) - ((L0043Lo i).toQ : ℝ) ≤ ((L0043Wq i).toQ : ℝ) := by
  intro i
  have h : (L0043Cq i).toQ - (L0043Lo i).toQ ≤ (L0043Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0043Hwhi : ∀ i, ((L0043Hi i).toQ : ℝ) - ((L0043Cq i).toQ : ℝ) ≤ ((L0043Wq i).toQ : ℝ) := by
  intro i
  have h : (L0043Hi i).toQ - (L0043Cq i).toQ ≤ (L0043Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0043Ctx : NLCtx L0043Cert :=
  mkCtx L0043Cert L0043Hlo L0043Hhi L0043Hwlo L0043Hwhi

/-- **The packed terminal accepts `L0043`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0043Term : pCheckTerm L0043W L0043Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0043TermPos : ∀ x ∈ L0043Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0043Ctx) L0043W_le L0043W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0043Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0043Shape pshapes_len)
    L0043Shape hpos hfoldPS L0043Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0043Bank {x : Fin 6 → ℝ} (hx : x ∈ L0043Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0043TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0044 -/

def L0044Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0044Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0044Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0044Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0044Cert : NLICert6 := mkRad2Cert L0044Lo L0044Hi L0044Cq L0044Wq

def L0044W : Fin 6 → PInt := rad2W L0044Cert

theorem L0044W_le : ∀ i, (L0044Cert.wq i).toQ ≤ (L0044W i).toQ := rad2W_le _

theorem L0044W_nonneg : ∀ i, 0 ≤ (L0044Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0044Wq i).toQ := by fin_cases i <;> norm_num [L0044Wq, QR.toQ]
  exact h

theorem L0044Shape : L0044Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0044Hlo : ∀ i, ((L0044Lo i).toQ : ℝ) ≤ ((L0044Cq i).toQ : ℝ) := by
  intro i
  have h : (L0044Lo i).toQ ≤ (L0044Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0044Hhi : ∀ i, ((L0044Cq i).toQ : ℝ) ≤ ((L0044Hi i).toQ : ℝ) := by
  intro i
  have h : (L0044Cq i).toQ ≤ (L0044Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0044Hwlo : ∀ i, ((L0044Cq i).toQ : ℝ) - ((L0044Lo i).toQ : ℝ) ≤ ((L0044Wq i).toQ : ℝ) := by
  intro i
  have h : (L0044Cq i).toQ - (L0044Lo i).toQ ≤ (L0044Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0044Hwhi : ∀ i, ((L0044Hi i).toQ : ℝ) - ((L0044Cq i).toQ : ℝ) ≤ ((L0044Wq i).toQ : ℝ) := by
  intro i
  have h : (L0044Hi i).toQ - (L0044Cq i).toQ ≤ (L0044Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0044Ctx : NLCtx L0044Cert :=
  mkCtx L0044Cert L0044Hlo L0044Hhi L0044Hwlo L0044Hwhi

/-- **The packed terminal accepts `L0044`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0044Term : pCheckTerm L0044W L0044Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0044TermPos : ∀ x ∈ L0044Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0044Ctx) L0044W_le L0044W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0044Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0044Shape pshapes_len)
    L0044Shape hpos hfoldPS L0044Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0044Bank {x : Fin 6 → ℝ} (hx : x ∈ L0044Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0044TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0045 -/

def L0045Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0045Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0045Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0045Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0045Cert : NLICert6 := mkRad2Cert L0045Lo L0045Hi L0045Cq L0045Wq

def L0045W : Fin 6 → PInt := rad2W L0045Cert

theorem L0045W_le : ∀ i, (L0045Cert.wq i).toQ ≤ (L0045W i).toQ := rad2W_le _

theorem L0045W_nonneg : ∀ i, 0 ≤ (L0045Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0045Wq i).toQ := by fin_cases i <;> norm_num [L0045Wq, QR.toQ]
  exact h

theorem L0045Shape : L0045Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0045Hlo : ∀ i, ((L0045Lo i).toQ : ℝ) ≤ ((L0045Cq i).toQ : ℝ) := by
  intro i
  have h : (L0045Lo i).toQ ≤ (L0045Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0045Hhi : ∀ i, ((L0045Cq i).toQ : ℝ) ≤ ((L0045Hi i).toQ : ℝ) := by
  intro i
  have h : (L0045Cq i).toQ ≤ (L0045Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0045Hwlo : ∀ i, ((L0045Cq i).toQ : ℝ) - ((L0045Lo i).toQ : ℝ) ≤ ((L0045Wq i).toQ : ℝ) := by
  intro i
  have h : (L0045Cq i).toQ - (L0045Lo i).toQ ≤ (L0045Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0045Hwhi : ∀ i, ((L0045Hi i).toQ : ℝ) - ((L0045Cq i).toQ : ℝ) ≤ ((L0045Wq i).toQ : ℝ) := by
  intro i
  have h : (L0045Hi i).toQ - (L0045Cq i).toQ ≤ (L0045Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0045Ctx : NLCtx L0045Cert :=
  mkCtx L0045Cert L0045Hlo L0045Hhi L0045Hwlo L0045Hwhi

/-- **The packed terminal accepts `L0045`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0045Term : pCheckTerm L0045W L0045Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0045TermPos : ∀ x ∈ L0045Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0045Ctx) L0045W_le L0045W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0045Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0045Shape pshapes_len)
    L0045Shape hpos hfoldPS L0045Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0045Bank {x : Fin 6 → ℝ} (hx : x ∈ L0045Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0045TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0046 -/

def L0046Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0046Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0046Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0046Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0046Cert : NLICert6 := mkRad2Cert L0046Lo L0046Hi L0046Cq L0046Wq

def L0046W : Fin 6 → PInt := rad2W L0046Cert

theorem L0046W_le : ∀ i, (L0046Cert.wq i).toQ ≤ (L0046W i).toQ := rad2W_le _

theorem L0046W_nonneg : ∀ i, 0 ≤ (L0046Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0046Wq i).toQ := by fin_cases i <;> norm_num [L0046Wq, QR.toQ]
  exact h

theorem L0046Shape : L0046Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0046Hlo : ∀ i, ((L0046Lo i).toQ : ℝ) ≤ ((L0046Cq i).toQ : ℝ) := by
  intro i
  have h : (L0046Lo i).toQ ≤ (L0046Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0046Hhi : ∀ i, ((L0046Cq i).toQ : ℝ) ≤ ((L0046Hi i).toQ : ℝ) := by
  intro i
  have h : (L0046Cq i).toQ ≤ (L0046Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0046Hwlo : ∀ i, ((L0046Cq i).toQ : ℝ) - ((L0046Lo i).toQ : ℝ) ≤ ((L0046Wq i).toQ : ℝ) := by
  intro i
  have h : (L0046Cq i).toQ - (L0046Lo i).toQ ≤ (L0046Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0046Hwhi : ∀ i, ((L0046Hi i).toQ : ℝ) - ((L0046Cq i).toQ : ℝ) ≤ ((L0046Wq i).toQ : ℝ) := by
  intro i
  have h : (L0046Hi i).toQ - (L0046Cq i).toQ ≤ (L0046Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0046Ctx : NLCtx L0046Cert :=
  mkCtx L0046Cert L0046Hlo L0046Hhi L0046Hwlo L0046Hwhi

/-- **The packed terminal accepts `L0046`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0046Term : pCheckTerm L0046W L0046Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0046TermPos : ∀ x ∈ L0046Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0046Ctx) L0046W_le L0046W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0046Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0046Shape pshapes_len)
    L0046Shape hpos hfoldPS L0046Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0046Bank {x : Fin 6 → ℝ} (hx : x ∈ L0046Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0046TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0047 -/

def L0047Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0047Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0047Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0047Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0047Cert : NLICert6 := mkRad2Cert L0047Lo L0047Hi L0047Cq L0047Wq

def L0047W : Fin 6 → PInt := rad2W L0047Cert

theorem L0047W_le : ∀ i, (L0047Cert.wq i).toQ ≤ (L0047W i).toQ := rad2W_le _

theorem L0047W_nonneg : ∀ i, 0 ≤ (L0047Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0047Wq i).toQ := by fin_cases i <;> norm_num [L0047Wq, QR.toQ]
  exact h

theorem L0047Shape : L0047Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0047Hlo : ∀ i, ((L0047Lo i).toQ : ℝ) ≤ ((L0047Cq i).toQ : ℝ) := by
  intro i
  have h : (L0047Lo i).toQ ≤ (L0047Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0047Hhi : ∀ i, ((L0047Cq i).toQ : ℝ) ≤ ((L0047Hi i).toQ : ℝ) := by
  intro i
  have h : (L0047Cq i).toQ ≤ (L0047Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0047Hwlo : ∀ i, ((L0047Cq i).toQ : ℝ) - ((L0047Lo i).toQ : ℝ) ≤ ((L0047Wq i).toQ : ℝ) := by
  intro i
  have h : (L0047Cq i).toQ - (L0047Lo i).toQ ≤ (L0047Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0047Hwhi : ∀ i, ((L0047Hi i).toQ : ℝ) - ((L0047Cq i).toQ : ℝ) ≤ ((L0047Wq i).toQ : ℝ) := by
  intro i
  have h : (L0047Hi i).toQ - (L0047Cq i).toQ ≤ (L0047Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0047Ctx : NLCtx L0047Cert :=
  mkCtx L0047Cert L0047Hlo L0047Hhi L0047Hwlo L0047Hwhi

/-- **The packed terminal accepts `L0047`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0047Term : pCheckTerm L0047W L0047Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0047TermPos : ∀ x ∈ L0047Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0047Ctx) L0047W_le L0047W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0047Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0047Shape pshapes_len)
    L0047Shape hpos hfoldPS L0047Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0047Bank {x : Fin 6 → ℝ} (hx : x ∈ L0047Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0047TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
