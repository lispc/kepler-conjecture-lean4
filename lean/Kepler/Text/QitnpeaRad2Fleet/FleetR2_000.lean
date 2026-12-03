/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_000 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0000 -/

def L0000Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0000Hi : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0000Cq : Fin 6 → QR := ![⟨(396033 : Int), 159999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0000Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0000Cert : NLICert6 := mkRad2Cert L0000Lo L0000Hi L0000Cq L0000Wq

def L0000W : Fin 6 → PInt := rad2W L0000Cert

theorem L0000W_le : ∀ i, (L0000Cert.wq i).toQ ≤ (L0000W i).toQ := rad2W_le _

theorem L0000W_nonneg : ∀ i, 0 ≤ (L0000Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0000Wq i).toQ := by fin_cases i <;> norm_num [L0000Wq, QR.toQ]
  exact h

theorem L0000Shape : L0000Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0000Hlo : ∀ i, ((L0000Lo i).toQ : ℝ) ≤ ((L0000Cq i).toQ : ℝ) := by
  intro i
  have h : (L0000Lo i).toQ ≤ (L0000Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0000Hhi : ∀ i, ((L0000Cq i).toQ : ℝ) ≤ ((L0000Hi i).toQ : ℝ) := by
  intro i
  have h : (L0000Cq i).toQ ≤ (L0000Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0000Hwlo : ∀ i, ((L0000Cq i).toQ : ℝ) - ((L0000Lo i).toQ : ℝ) ≤ ((L0000Wq i).toQ : ℝ) := by
  intro i
  have h : (L0000Cq i).toQ - (L0000Lo i).toQ ≤ (L0000Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0000Hwhi : ∀ i, ((L0000Hi i).toQ : ℝ) - ((L0000Cq i).toQ : ℝ) ≤ ((L0000Wq i).toQ : ℝ) := by
  intro i
  have h : (L0000Hi i).toQ - (L0000Cq i).toQ ≤ (L0000Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0000Ctx : NLCtx L0000Cert :=
  mkCtx L0000Cert L0000Hlo L0000Hhi L0000Hwlo L0000Hwhi

/-- **The packed terminal accepts `L0000`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0000Term : pCheckTerm L0000W L0000Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0000TermPos : ∀ x ∈ L0000Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0000Ctx) L0000W_le L0000W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0000Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0000Shape pshapes_len)
    L0000Shape hpos hfoldPS L0000Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0000Bank {x : Fin 6 → ℝ} (hx : x ∈ L0000Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0000TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0001 -/

def L0001Lo : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0001Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0001Cq : Fin 6 → QR := ![⟨(399779 : Int), 159999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0001Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0001Cert : NLICert6 := mkRad2Cert L0001Lo L0001Hi L0001Cq L0001Wq

def L0001W : Fin 6 → PInt := rad2W L0001Cert

theorem L0001W_le : ∀ i, (L0001Cert.wq i).toQ ≤ (L0001W i).toQ := rad2W_le _

theorem L0001W_nonneg : ∀ i, 0 ≤ (L0001Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0001Wq i).toQ := by fin_cases i <;> norm_num [L0001Wq, QR.toQ]
  exact h

theorem L0001Shape : L0001Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0001Hlo : ∀ i, ((L0001Lo i).toQ : ℝ) ≤ ((L0001Cq i).toQ : ℝ) := by
  intro i
  have h : (L0001Lo i).toQ ≤ (L0001Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0001Hhi : ∀ i, ((L0001Cq i).toQ : ℝ) ≤ ((L0001Hi i).toQ : ℝ) := by
  intro i
  have h : (L0001Cq i).toQ ≤ (L0001Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0001Hwlo : ∀ i, ((L0001Cq i).toQ : ℝ) - ((L0001Lo i).toQ : ℝ) ≤ ((L0001Wq i).toQ : ℝ) := by
  intro i
  have h : (L0001Cq i).toQ - (L0001Lo i).toQ ≤ (L0001Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0001Hwhi : ∀ i, ((L0001Hi i).toQ : ℝ) - ((L0001Cq i).toQ : ℝ) ≤ ((L0001Wq i).toQ : ℝ) := by
  intro i
  have h : (L0001Hi i).toQ - (L0001Cq i).toQ ≤ (L0001Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0001Ctx : NLCtx L0001Cert :=
  mkCtx L0001Cert L0001Hlo L0001Hhi L0001Hwlo L0001Hwhi

/-- **The packed terminal accepts `L0001`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0001Term : pCheckTerm L0001W L0001Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0001TermPos : ∀ x ∈ L0001Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0001Ctx) L0001W_le L0001W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0001Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0001Shape pshapes_len)
    L0001Shape hpos hfoldPS L0001Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0001Bank {x : Fin 6 → ℝ} (hx : x ∈ L0001Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0001TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0002 -/

def L0002Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0002Hi : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0002Cq : Fin 6 → QR := ![⟨(396033 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0002Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0002Cert : NLICert6 := mkRad2Cert L0002Lo L0002Hi L0002Cq L0002Wq

def L0002W : Fin 6 → PInt := rad2W L0002Cert

theorem L0002W_le : ∀ i, (L0002Cert.wq i).toQ ≤ (L0002W i).toQ := rad2W_le _

theorem L0002W_nonneg : ∀ i, 0 ≤ (L0002Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0002Wq i).toQ := by fin_cases i <;> norm_num [L0002Wq, QR.toQ]
  exact h

theorem L0002Shape : L0002Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0002Hlo : ∀ i, ((L0002Lo i).toQ : ℝ) ≤ ((L0002Cq i).toQ : ℝ) := by
  intro i
  have h : (L0002Lo i).toQ ≤ (L0002Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0002Hhi : ∀ i, ((L0002Cq i).toQ : ℝ) ≤ ((L0002Hi i).toQ : ℝ) := by
  intro i
  have h : (L0002Cq i).toQ ≤ (L0002Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0002Hwlo : ∀ i, ((L0002Cq i).toQ : ℝ) - ((L0002Lo i).toQ : ℝ) ≤ ((L0002Wq i).toQ : ℝ) := by
  intro i
  have h : (L0002Cq i).toQ - (L0002Lo i).toQ ≤ (L0002Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0002Hwhi : ∀ i, ((L0002Hi i).toQ : ℝ) - ((L0002Cq i).toQ : ℝ) ≤ ((L0002Wq i).toQ : ℝ) := by
  intro i
  have h : (L0002Hi i).toQ - (L0002Cq i).toQ ≤ (L0002Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0002Ctx : NLCtx L0002Cert :=
  mkCtx L0002Cert L0002Hlo L0002Hhi L0002Hwlo L0002Hwhi

/-- **The packed terminal accepts `L0002`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0002Term : pCheckTerm L0002W L0002Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0002TermPos : ∀ x ∈ L0002Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0002Ctx) L0002W_le L0002W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0002Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0002Shape pshapes_len)
    L0002Shape hpos hfoldPS L0002Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0002Bank {x : Fin 6 → ℝ} (hx : x ∈ L0002Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0002TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0003 -/

def L0003Lo : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0003Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0003Cq : Fin 6 → QR := ![⟨(399779 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0003Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0003Cert : NLICert6 := mkRad2Cert L0003Lo L0003Hi L0003Cq L0003Wq

def L0003W : Fin 6 → PInt := rad2W L0003Cert

theorem L0003W_le : ∀ i, (L0003Cert.wq i).toQ ≤ (L0003W i).toQ := rad2W_le _

theorem L0003W_nonneg : ∀ i, 0 ≤ (L0003Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0003Wq i).toQ := by fin_cases i <;> norm_num [L0003Wq, QR.toQ]
  exact h

theorem L0003Shape : L0003Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0003Hlo : ∀ i, ((L0003Lo i).toQ : ℝ) ≤ ((L0003Cq i).toQ : ℝ) := by
  intro i
  have h : (L0003Lo i).toQ ≤ (L0003Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0003Hhi : ∀ i, ((L0003Cq i).toQ : ℝ) ≤ ((L0003Hi i).toQ : ℝ) := by
  intro i
  have h : (L0003Cq i).toQ ≤ (L0003Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0003Hwlo : ∀ i, ((L0003Cq i).toQ : ℝ) - ((L0003Lo i).toQ : ℝ) ≤ ((L0003Wq i).toQ : ℝ) := by
  intro i
  have h : (L0003Cq i).toQ - (L0003Lo i).toQ ≤ (L0003Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0003Hwhi : ∀ i, ((L0003Hi i).toQ : ℝ) - ((L0003Cq i).toQ : ℝ) ≤ ((L0003Wq i).toQ : ℝ) := by
  intro i
  have h : (L0003Hi i).toQ - (L0003Cq i).toQ ≤ (L0003Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0003Ctx : NLCtx L0003Cert :=
  mkCtx L0003Cert L0003Hlo L0003Hhi L0003Hwlo L0003Hwhi

/-- **The packed terminal accepts `L0003`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0003Term : pCheckTerm L0003W L0003Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0003TermPos : ∀ x ∈ L0003Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0003Ctx) L0003W_le L0003W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0003Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0003Shape pshapes_len)
    L0003Shape hpos hfoldPS L0003Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0003Bank {x : Fin 6 → ℝ} (hx : x ∈ L0003Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0003TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0004 -/

def L0004Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0004Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0004Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0004Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0004Cert : NLICert6 := mkRad2Cert L0004Lo L0004Hi L0004Cq L0004Wq

def L0004W : Fin 6 → PInt := rad2W L0004Cert

theorem L0004W_le : ∀ i, (L0004Cert.wq i).toQ ≤ (L0004W i).toQ := rad2W_le _

theorem L0004W_nonneg : ∀ i, 0 ≤ (L0004Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0004Wq i).toQ := by fin_cases i <;> norm_num [L0004Wq, QR.toQ]
  exact h

theorem L0004Shape : L0004Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0004Hlo : ∀ i, ((L0004Lo i).toQ : ℝ) ≤ ((L0004Cq i).toQ : ℝ) := by
  intro i
  have h : (L0004Lo i).toQ ≤ (L0004Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0004Hhi : ∀ i, ((L0004Cq i).toQ : ℝ) ≤ ((L0004Hi i).toQ : ℝ) := by
  intro i
  have h : (L0004Cq i).toQ ≤ (L0004Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0004Hwlo : ∀ i, ((L0004Cq i).toQ : ℝ) - ((L0004Lo i).toQ : ℝ) ≤ ((L0004Wq i).toQ : ℝ) := by
  intro i
  have h : (L0004Cq i).toQ - (L0004Lo i).toQ ≤ (L0004Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0004Hwhi : ∀ i, ((L0004Hi i).toQ : ℝ) - ((L0004Cq i).toQ : ℝ) ≤ ((L0004Wq i).toQ : ℝ) := by
  intro i
  have h : (L0004Hi i).toQ - (L0004Cq i).toQ ≤ (L0004Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0004Ctx : NLCtx L0004Cert :=
  mkCtx L0004Cert L0004Hlo L0004Hhi L0004Hwlo L0004Hwhi

/-- **The packed terminal accepts `L0004`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0004Term : pCheckTerm L0004W L0004Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0004TermPos : ∀ x ∈ L0004Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0004Ctx) L0004W_le L0004W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0004Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0004Shape pshapes_len)
    L0004Shape hpos hfoldPS L0004Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0004Bank {x : Fin 6 → ℝ} (hx : x ∈ L0004Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0004TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0005 -/

def L0005Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0005Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0005Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0005Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0005Cert : NLICert6 := mkRad2Cert L0005Lo L0005Hi L0005Cq L0005Wq

def L0005W : Fin 6 → PInt := rad2W L0005Cert

theorem L0005W_le : ∀ i, (L0005Cert.wq i).toQ ≤ (L0005W i).toQ := rad2W_le _

theorem L0005W_nonneg : ∀ i, 0 ≤ (L0005Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0005Wq i).toQ := by fin_cases i <;> norm_num [L0005Wq, QR.toQ]
  exact h

theorem L0005Shape : L0005Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0005Hlo : ∀ i, ((L0005Lo i).toQ : ℝ) ≤ ((L0005Cq i).toQ : ℝ) := by
  intro i
  have h : (L0005Lo i).toQ ≤ (L0005Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0005Hhi : ∀ i, ((L0005Cq i).toQ : ℝ) ≤ ((L0005Hi i).toQ : ℝ) := by
  intro i
  have h : (L0005Cq i).toQ ≤ (L0005Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0005Hwlo : ∀ i, ((L0005Cq i).toQ : ℝ) - ((L0005Lo i).toQ : ℝ) ≤ ((L0005Wq i).toQ : ℝ) := by
  intro i
  have h : (L0005Cq i).toQ - (L0005Lo i).toQ ≤ (L0005Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0005Hwhi : ∀ i, ((L0005Hi i).toQ : ℝ) - ((L0005Cq i).toQ : ℝ) ≤ ((L0005Wq i).toQ : ℝ) := by
  intro i
  have h : (L0005Hi i).toQ - (L0005Cq i).toQ ≤ (L0005Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0005Ctx : NLCtx L0005Cert :=
  mkCtx L0005Cert L0005Hlo L0005Hhi L0005Hwlo L0005Hwhi

/-- **The packed terminal accepts `L0005`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0005Term : pCheckTerm L0005W L0005Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0005TermPos : ∀ x ∈ L0005Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0005Ctx) L0005W_le L0005W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0005Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0005Shape pshapes_len)
    L0005Shape hpos hfoldPS L0005Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0005Bank {x : Fin 6 → ℝ} (hx : x ∈ L0005Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0005TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0006 -/

def L0006Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0006Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0006Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0006Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0006Cert : NLICert6 := mkRad2Cert L0006Lo L0006Hi L0006Cq L0006Wq

def L0006W : Fin 6 → PInt := rad2W L0006Cert

theorem L0006W_le : ∀ i, (L0006Cert.wq i).toQ ≤ (L0006W i).toQ := rad2W_le _

theorem L0006W_nonneg : ∀ i, 0 ≤ (L0006Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0006Wq i).toQ := by fin_cases i <;> norm_num [L0006Wq, QR.toQ]
  exact h

theorem L0006Shape : L0006Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0006Hlo : ∀ i, ((L0006Lo i).toQ : ℝ) ≤ ((L0006Cq i).toQ : ℝ) := by
  intro i
  have h : (L0006Lo i).toQ ≤ (L0006Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0006Hhi : ∀ i, ((L0006Cq i).toQ : ℝ) ≤ ((L0006Hi i).toQ : ℝ) := by
  intro i
  have h : (L0006Cq i).toQ ≤ (L0006Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0006Hwlo : ∀ i, ((L0006Cq i).toQ : ℝ) - ((L0006Lo i).toQ : ℝ) ≤ ((L0006Wq i).toQ : ℝ) := by
  intro i
  have h : (L0006Cq i).toQ - (L0006Lo i).toQ ≤ (L0006Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0006Hwhi : ∀ i, ((L0006Hi i).toQ : ℝ) - ((L0006Cq i).toQ : ℝ) ≤ ((L0006Wq i).toQ : ℝ) := by
  intro i
  have h : (L0006Hi i).toQ - (L0006Cq i).toQ ≤ (L0006Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0006Ctx : NLCtx L0006Cert :=
  mkCtx L0006Cert L0006Hlo L0006Hhi L0006Hwlo L0006Hwhi

/-- **The packed terminal accepts `L0006`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0006Term : pCheckTerm L0006W L0006Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0006TermPos : ∀ x ∈ L0006Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0006Ctx) L0006W_le L0006W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0006Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0006Shape pshapes_len)
    L0006Shape hpos hfoldPS L0006Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0006Bank {x : Fin 6 → ℝ} (hx : x ∈ L0006Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0006TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0007 -/

def L0007Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0007Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0007Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(402897 : Int), 199999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0007Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0007Cert : NLICert6 := mkRad2Cert L0007Lo L0007Hi L0007Cq L0007Wq

def L0007W : Fin 6 → PInt := rad2W L0007Cert

theorem L0007W_le : ∀ i, (L0007Cert.wq i).toQ ≤ (L0007W i).toQ := rad2W_le _

theorem L0007W_nonneg : ∀ i, 0 ≤ (L0007Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0007Wq i).toQ := by fin_cases i <;> norm_num [L0007Wq, QR.toQ]
  exact h

theorem L0007Shape : L0007Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0007Hlo : ∀ i, ((L0007Lo i).toQ : ℝ) ≤ ((L0007Cq i).toQ : ℝ) := by
  intro i
  have h : (L0007Lo i).toQ ≤ (L0007Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0007Hhi : ∀ i, ((L0007Cq i).toQ : ℝ) ≤ ((L0007Hi i).toQ : ℝ) := by
  intro i
  have h : (L0007Cq i).toQ ≤ (L0007Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0007Hwlo : ∀ i, ((L0007Cq i).toQ : ℝ) - ((L0007Lo i).toQ : ℝ) ≤ ((L0007Wq i).toQ : ℝ) := by
  intro i
  have h : (L0007Cq i).toQ - (L0007Lo i).toQ ≤ (L0007Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0007Hwhi : ∀ i, ((L0007Hi i).toQ : ℝ) - ((L0007Cq i).toQ : ℝ) ≤ ((L0007Wq i).toQ : ℝ) := by
  intro i
  have h : (L0007Hi i).toQ - (L0007Cq i).toQ ≤ (L0007Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0007Ctx : NLCtx L0007Cert :=
  mkCtx L0007Cert L0007Hlo L0007Hhi L0007Hwlo L0007Hwhi

/-- **The packed terminal accepts `L0007`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0007Term : pCheckTerm L0007W L0007Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0007TermPos : ∀ x ∈ L0007Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0007Ctx) L0007W_le L0007W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0007Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0007Shape pshapes_len)
    L0007Shape hpos hfoldPS L0007Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0007Bank {x : Fin 6 → ℝ} (hx : x ∈ L0007Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0007TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0008 -/

def L0008Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0008Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0008Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(408691 : Int), 199999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0008Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0008Cert : NLICert6 := mkRad2Cert L0008Lo L0008Hi L0008Cq L0008Wq

def L0008W : Fin 6 → PInt := rad2W L0008Cert

theorem L0008W_le : ∀ i, (L0008Cert.wq i).toQ ≤ (L0008W i).toQ := rad2W_le _

theorem L0008W_nonneg : ∀ i, 0 ≤ (L0008Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0008Wq i).toQ := by fin_cases i <;> norm_num [L0008Wq, QR.toQ]
  exact h

theorem L0008Shape : L0008Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0008Hlo : ∀ i, ((L0008Lo i).toQ : ℝ) ≤ ((L0008Cq i).toQ : ℝ) := by
  intro i
  have h : (L0008Lo i).toQ ≤ (L0008Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0008Hhi : ∀ i, ((L0008Cq i).toQ : ℝ) ≤ ((L0008Hi i).toQ : ℝ) := by
  intro i
  have h : (L0008Cq i).toQ ≤ (L0008Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0008Hwlo : ∀ i, ((L0008Cq i).toQ : ℝ) - ((L0008Lo i).toQ : ℝ) ≤ ((L0008Wq i).toQ : ℝ) := by
  intro i
  have h : (L0008Cq i).toQ - (L0008Lo i).toQ ≤ (L0008Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0008Hwhi : ∀ i, ((L0008Hi i).toQ : ℝ) - ((L0008Cq i).toQ : ℝ) ≤ ((L0008Wq i).toQ : ℝ) := by
  intro i
  have h : (L0008Hi i).toQ - (L0008Cq i).toQ ≤ (L0008Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0008Ctx : NLCtx L0008Cert :=
  mkCtx L0008Cert L0008Hlo L0008Hhi L0008Hwlo L0008Hwhi

/-- **The packed terminal accepts `L0008`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0008Term : pCheckTerm L0008W L0008Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0008TermPos : ∀ x ∈ L0008Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0008Ctx) L0008W_le L0008W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0008Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0008Shape pshapes_len)
    L0008Shape hpos hfoldPS L0008Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0008Bank {x : Fin 6 → ℝ} (hx : x ∈ L0008Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0008TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0009 -/

def L0009Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0009Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0009Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0009Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0009Cert : NLICert6 := mkRad2Cert L0009Lo L0009Hi L0009Cq L0009Wq

def L0009W : Fin 6 → PInt := rad2W L0009Cert

theorem L0009W_le : ∀ i, (L0009Cert.wq i).toQ ≤ (L0009W i).toQ := rad2W_le _

theorem L0009W_nonneg : ∀ i, 0 ≤ (L0009Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0009Wq i).toQ := by fin_cases i <;> norm_num [L0009Wq, QR.toQ]
  exact h

theorem L0009Shape : L0009Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0009Hlo : ∀ i, ((L0009Lo i).toQ : ℝ) ≤ ((L0009Cq i).toQ : ℝ) := by
  intro i
  have h : (L0009Lo i).toQ ≤ (L0009Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0009Hhi : ∀ i, ((L0009Cq i).toQ : ℝ) ≤ ((L0009Hi i).toQ : ℝ) := by
  intro i
  have h : (L0009Cq i).toQ ≤ (L0009Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0009Hwlo : ∀ i, ((L0009Cq i).toQ : ℝ) - ((L0009Lo i).toQ : ℝ) ≤ ((L0009Wq i).toQ : ℝ) := by
  intro i
  have h : (L0009Cq i).toQ - (L0009Lo i).toQ ≤ (L0009Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0009Hwhi : ∀ i, ((L0009Hi i).toQ : ℝ) - ((L0009Cq i).toQ : ℝ) ≤ ((L0009Wq i).toQ : ℝ) := by
  intro i
  have h : (L0009Hi i).toQ - (L0009Cq i).toQ ≤ (L0009Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0009Ctx : NLCtx L0009Cert :=
  mkCtx L0009Cert L0009Hlo L0009Hhi L0009Hwlo L0009Hwhi

/-- **The packed terminal accepts `L0009`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0009Term : pCheckTerm L0009W L0009Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0009TermPos : ∀ x ∈ L0009Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0009Ctx) L0009W_le L0009W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0009Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0009Shape pshapes_len)
    L0009Shape hpos hfoldPS L0009Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0009Bank {x : Fin 6 → ℝ} (hx : x ∈ L0009Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0009TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0010 -/

def L0010Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0010Hi : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0010Cq : Fin 6 → QR := ![⟨(16141 : Int), 6399⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(27285119 : Int), 9999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0010Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 9999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0010Cert : NLICert6 := mkRad2Cert L0010Lo L0010Hi L0010Cq L0010Wq

def L0010W : Fin 6 → PInt := rad2W L0010Cert

theorem L0010W_le : ∀ i, (L0010Cert.wq i).toQ ≤ (L0010W i).toQ := rad2W_le _

theorem L0010W_nonneg : ∀ i, 0 ≤ (L0010Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0010Wq i).toQ := by fin_cases i <;> norm_num [L0010Wq, QR.toQ]
  exact h

theorem L0010Shape : L0010Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0010Hlo : ∀ i, ((L0010Lo i).toQ : ℝ) ≤ ((L0010Cq i).toQ : ℝ) := by
  intro i
  have h : (L0010Lo i).toQ ≤ (L0010Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0010Hhi : ∀ i, ((L0010Cq i).toQ : ℝ) ≤ ((L0010Hi i).toQ : ℝ) := by
  intro i
  have h : (L0010Cq i).toQ ≤ (L0010Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0010Hwlo : ∀ i, ((L0010Cq i).toQ : ℝ) - ((L0010Lo i).toQ : ℝ) ≤ ((L0010Wq i).toQ : ℝ) := by
  intro i
  have h : (L0010Cq i).toQ - (L0010Lo i).toQ ≤ (L0010Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0010Hwhi : ∀ i, ((L0010Hi i).toQ : ℝ) - ((L0010Cq i).toQ : ℝ) ≤ ((L0010Wq i).toQ : ℝ) := by
  intro i
  have h : (L0010Hi i).toQ - (L0010Cq i).toQ ≤ (L0010Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0010Ctx : NLCtx L0010Cert :=
  mkCtx L0010Cert L0010Hlo L0010Hhi L0010Hwlo L0010Hwhi

/-- **The packed terminal accepts `L0010`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0010Term : pCheckTerm L0010W L0010Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0010TermPos : ∀ x ∈ L0010Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0010Ctx) L0010W_le L0010W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0010Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0010Shape pshapes_len)
    L0010Shape hpos hfoldPS L0010Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0010Bank {x : Fin 6 → ℝ} (hx : x ∈ L0010Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0010TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0011 -/

def L0011Lo : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0011Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0011Cq : Fin 6 → QR := ![⟨(407271 : Int), 159999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(5412617 : Int), 1999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0011Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 9999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0011Cert : NLICert6 := mkRad2Cert L0011Lo L0011Hi L0011Cq L0011Wq

def L0011W : Fin 6 → PInt := rad2W L0011Cert

theorem L0011W_le : ∀ i, (L0011Cert.wq i).toQ ≤ (L0011W i).toQ := rad2W_le _

theorem L0011W_nonneg : ∀ i, 0 ≤ (L0011Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0011Wq i).toQ := by fin_cases i <;> norm_num [L0011Wq, QR.toQ]
  exact h

theorem L0011Shape : L0011Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0011Hlo : ∀ i, ((L0011Lo i).toQ : ℝ) ≤ ((L0011Cq i).toQ : ℝ) := by
  intro i
  have h : (L0011Lo i).toQ ≤ (L0011Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0011Hhi : ∀ i, ((L0011Cq i).toQ : ℝ) ≤ ((L0011Hi i).toQ : ℝ) := by
  intro i
  have h : (L0011Cq i).toQ ≤ (L0011Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0011Hwlo : ∀ i, ((L0011Cq i).toQ : ℝ) - ((L0011Lo i).toQ : ℝ) ≤ ((L0011Wq i).toQ : ℝ) := by
  intro i
  have h : (L0011Cq i).toQ - (L0011Lo i).toQ ≤ (L0011Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0011Hwhi : ∀ i, ((L0011Hi i).toQ : ℝ) - ((L0011Cq i).toQ : ℝ) ≤ ((L0011Wq i).toQ : ℝ) := by
  intro i
  have h : (L0011Hi i).toQ - (L0011Cq i).toQ ≤ (L0011Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0011Ctx : NLCtx L0011Cert :=
  mkCtx L0011Cert L0011Hlo L0011Hhi L0011Hwlo L0011Hwhi

/-- **The packed terminal accepts `L0011`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0011Term : pCheckTerm L0011W L0011Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0011TermPos : ∀ x ∈ L0011Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0011Ctx) L0011W_le L0011W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0011Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0011Shape pshapes_len)
    L0011Shape hpos hfoldPS L0011Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0011Bank {x : Fin 6 → ℝ} (hx : x ∈ L0011Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0011TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0012 -/

def L0012Lo : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0012Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0012Cq : Fin 6 → QR := ![⟨(407271 : Int), 159999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(27285119 : Int), 9999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0012Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 9999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0012Cert : NLICert6 := mkRad2Cert L0012Lo L0012Hi L0012Cq L0012Wq

def L0012W : Fin 6 → PInt := rad2W L0012Cert

theorem L0012W_le : ∀ i, (L0012Cert.wq i).toQ ≤ (L0012W i).toQ := rad2W_le _

theorem L0012W_nonneg : ∀ i, 0 ≤ (L0012Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0012Wq i).toQ := by fin_cases i <;> norm_num [L0012Wq, QR.toQ]
  exact h

theorem L0012Shape : L0012Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0012Hlo : ∀ i, ((L0012Lo i).toQ : ℝ) ≤ ((L0012Cq i).toQ : ℝ) := by
  intro i
  have h : (L0012Lo i).toQ ≤ (L0012Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0012Hhi : ∀ i, ((L0012Cq i).toQ : ℝ) ≤ ((L0012Hi i).toQ : ℝ) := by
  intro i
  have h : (L0012Cq i).toQ ≤ (L0012Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0012Hwlo : ∀ i, ((L0012Cq i).toQ : ℝ) - ((L0012Lo i).toQ : ℝ) ≤ ((L0012Wq i).toQ : ℝ) := by
  intro i
  have h : (L0012Cq i).toQ - (L0012Lo i).toQ ≤ (L0012Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0012Hwhi : ∀ i, ((L0012Hi i).toQ : ℝ) - ((L0012Cq i).toQ : ℝ) ≤ ((L0012Wq i).toQ : ℝ) := by
  intro i
  have h : (L0012Hi i).toQ - (L0012Cq i).toQ ≤ (L0012Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0012Ctx : NLCtx L0012Cert :=
  mkCtx L0012Cert L0012Hlo L0012Hhi L0012Hwlo L0012Hwhi

/-- **The packed terminal accepts `L0012`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0012Term : pCheckTerm L0012W L0012Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0012TermPos : ∀ x ∈ L0012Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0012Ctx) L0012W_le L0012W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0012Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0012Shape pshapes_len)
    L0012Shape hpos hfoldPS L0012Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0012Bank {x : Fin 6 → ℝ} (hx : x ∈ L0012Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0012TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0013 -/

def L0013Lo : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0013Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0013Cq : Fin 6 → QR := ![⟨(407271 : Int), 159999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0013Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0013Cert : NLICert6 := mkRad2Cert L0013Lo L0013Hi L0013Cq L0013Wq

def L0013W : Fin 6 → PInt := rad2W L0013Cert

theorem L0013W_le : ∀ i, (L0013Cert.wq i).toQ ≤ (L0013W i).toQ := rad2W_le _

theorem L0013W_nonneg : ∀ i, 0 ≤ (L0013Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0013Wq i).toQ := by fin_cases i <;> norm_num [L0013Wq, QR.toQ]
  exact h

theorem L0013Shape : L0013Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0013Hlo : ∀ i, ((L0013Lo i).toQ : ℝ) ≤ ((L0013Cq i).toQ : ℝ) := by
  intro i
  have h : (L0013Lo i).toQ ≤ (L0013Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0013Hhi : ∀ i, ((L0013Cq i).toQ : ℝ) ≤ ((L0013Hi i).toQ : ℝ) := by
  intro i
  have h : (L0013Cq i).toQ ≤ (L0013Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0013Hwlo : ∀ i, ((L0013Cq i).toQ : ℝ) - ((L0013Lo i).toQ : ℝ) ≤ ((L0013Wq i).toQ : ℝ) := by
  intro i
  have h : (L0013Cq i).toQ - (L0013Lo i).toQ ≤ (L0013Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0013Hwhi : ∀ i, ((L0013Hi i).toQ : ℝ) - ((L0013Cq i).toQ : ℝ) ≤ ((L0013Wq i).toQ : ℝ) := by
  intro i
  have h : (L0013Hi i).toQ - (L0013Cq i).toQ ≤ (L0013Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0013Ctx : NLCtx L0013Cert :=
  mkCtx L0013Cert L0013Hlo L0013Hhi L0013Hwlo L0013Hwhi

/-- **The packed terminal accepts `L0013`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0013Term : pCheckTerm L0013W L0013Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0013TermPos : ∀ x ∈ L0013Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0013Ctx) L0013W_le L0013W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0013Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0013Shape pshapes_len)
    L0013Shape hpos hfoldPS L0013Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0013Bank {x : Fin 6 → ℝ} (hx : x ∈ L0013Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0013TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0014 -/

def L0014Lo : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0014Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0014Cq : Fin 6 → QR := ![⟨(407271 : Int), 159999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0014Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0014Cert : NLICert6 := mkRad2Cert L0014Lo L0014Hi L0014Cq L0014Wq

def L0014W : Fin 6 → PInt := rad2W L0014Cert

theorem L0014W_le : ∀ i, (L0014Cert.wq i).toQ ≤ (L0014W i).toQ := rad2W_le _

theorem L0014W_nonneg : ∀ i, 0 ≤ (L0014Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0014Wq i).toQ := by fin_cases i <;> norm_num [L0014Wq, QR.toQ]
  exact h

theorem L0014Shape : L0014Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0014Hlo : ∀ i, ((L0014Lo i).toQ : ℝ) ≤ ((L0014Cq i).toQ : ℝ) := by
  intro i
  have h : (L0014Lo i).toQ ≤ (L0014Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0014Hhi : ∀ i, ((L0014Cq i).toQ : ℝ) ≤ ((L0014Hi i).toQ : ℝ) := by
  intro i
  have h : (L0014Cq i).toQ ≤ (L0014Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0014Hwlo : ∀ i, ((L0014Cq i).toQ : ℝ) - ((L0014Lo i).toQ : ℝ) ≤ ((L0014Wq i).toQ : ℝ) := by
  intro i
  have h : (L0014Cq i).toQ - (L0014Lo i).toQ ≤ (L0014Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0014Hwhi : ∀ i, ((L0014Hi i).toQ : ℝ) - ((L0014Cq i).toQ : ℝ) ≤ ((L0014Wq i).toQ : ℝ) := by
  intro i
  have h : (L0014Hi i).toQ - (L0014Cq i).toQ ≤ (L0014Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0014Ctx : NLCtx L0014Cert :=
  mkCtx L0014Cert L0014Hlo L0014Hhi L0014Hwlo L0014Hwhi

/-- **The packed terminal accepts `L0014`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0014Term : pCheckTerm L0014W L0014Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0014TermPos : ∀ x ∈ L0014Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0014Ctx) L0014W_le L0014W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0014Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0014Shape pshapes_len)
    L0014Shape hpos hfoldPS L0014Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0014Bank {x : Fin 6 → ℝ} (hx : x ∈ L0014Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0014TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0015 -/

def L0015Lo : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0015Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0015Cq : Fin 6 → QR := ![⟨(407271 : Int), 159999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0015Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0015Cert : NLICert6 := mkRad2Cert L0015Lo L0015Hi L0015Cq L0015Wq

def L0015W : Fin 6 → PInt := rad2W L0015Cert

theorem L0015W_le : ∀ i, (L0015Cert.wq i).toQ ≤ (L0015W i).toQ := rad2W_le _

theorem L0015W_nonneg : ∀ i, 0 ≤ (L0015Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0015Wq i).toQ := by fin_cases i <;> norm_num [L0015Wq, QR.toQ]
  exact h

theorem L0015Shape : L0015Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0015Hlo : ∀ i, ((L0015Lo i).toQ : ℝ) ≤ ((L0015Cq i).toQ : ℝ) := by
  intro i
  have h : (L0015Lo i).toQ ≤ (L0015Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0015Hhi : ∀ i, ((L0015Cq i).toQ : ℝ) ≤ ((L0015Hi i).toQ : ℝ) := by
  intro i
  have h : (L0015Cq i).toQ ≤ (L0015Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0015Hwlo : ∀ i, ((L0015Cq i).toQ : ℝ) - ((L0015Lo i).toQ : ℝ) ≤ ((L0015Wq i).toQ : ℝ) := by
  intro i
  have h : (L0015Cq i).toQ - (L0015Lo i).toQ ≤ (L0015Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0015Hwhi : ∀ i, ((L0015Hi i).toQ : ℝ) - ((L0015Cq i).toQ : ℝ) ≤ ((L0015Wq i).toQ : ℝ) := by
  intro i
  have h : (L0015Hi i).toQ - (L0015Cq i).toQ ≤ (L0015Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0015Ctx : NLCtx L0015Cert :=
  mkCtx L0015Cert L0015Hlo L0015Hhi L0015Hwlo L0015Hwhi

/-- **The packed terminal accepts `L0015`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0015Term : pCheckTerm L0015W L0015Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0015TermPos : ∀ x ∈ L0015Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0015Ctx) L0015W_le L0015W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0015Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0015Shape pshapes_len)
    L0015Shape hpos hfoldPS L0015Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0015Bank {x : Fin 6 → ℝ} (hx : x ∈ L0015Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0015TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
