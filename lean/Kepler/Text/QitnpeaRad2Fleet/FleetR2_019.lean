/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_019 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0304 -/

def L0304Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0304Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0304Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0304Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0304Cert : NLICert6 := mkRad2Cert L0304Lo L0304Hi L0304Cq L0304Wq

def L0304W : Fin 6 → PInt := rad2W L0304Cert

theorem L0304W_le : ∀ i, (L0304Cert.wq i).toQ ≤ (L0304W i).toQ := rad2W_le _

theorem L0304W_nonneg : ∀ i, 0 ≤ (L0304Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0304Wq i).toQ := by fin_cases i <;> norm_num [L0304Wq, QR.toQ]
  exact h

theorem L0304Shape : L0304Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0304Hlo : ∀ i, ((L0304Lo i).toQ : ℝ) ≤ ((L0304Cq i).toQ : ℝ) := by
  intro i
  have h : (L0304Lo i).toQ ≤ (L0304Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0304Hhi : ∀ i, ((L0304Cq i).toQ : ℝ) ≤ ((L0304Hi i).toQ : ℝ) := by
  intro i
  have h : (L0304Cq i).toQ ≤ (L0304Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0304Hwlo : ∀ i, ((L0304Cq i).toQ : ℝ) - ((L0304Lo i).toQ : ℝ) ≤ ((L0304Wq i).toQ : ℝ) := by
  intro i
  have h : (L0304Cq i).toQ - (L0304Lo i).toQ ≤ (L0304Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0304Hwhi : ∀ i, ((L0304Hi i).toQ : ℝ) - ((L0304Cq i).toQ : ℝ) ≤ ((L0304Wq i).toQ : ℝ) := by
  intro i
  have h : (L0304Hi i).toQ - (L0304Cq i).toQ ≤ (L0304Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0304Ctx : NLCtx L0304Cert :=
  mkCtx L0304Cert L0304Hlo L0304Hhi L0304Hwlo L0304Hwhi

/-- **The packed terminal accepts `L0304`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0304Term : pCheckTerm L0304W L0304Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0304TermPos : ∀ x ∈ L0304Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0304Ctx) L0304W_le L0304W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0304Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0304Shape pshapes_len)
    L0304Shape hpos hfoldPS L0304Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0304Bank {x : Fin 6 → ℝ} (hx : x ∈ L0304Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0304TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0305 -/

def L0305Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0305Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0305Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0305Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0305Cert : NLICert6 := mkRad2Cert L0305Lo L0305Hi L0305Cq L0305Wq

def L0305W : Fin 6 → PInt := rad2W L0305Cert

theorem L0305W_le : ∀ i, (L0305Cert.wq i).toQ ≤ (L0305W i).toQ := rad2W_le _

theorem L0305W_nonneg : ∀ i, 0 ≤ (L0305Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0305Wq i).toQ := by fin_cases i <;> norm_num [L0305Wq, QR.toQ]
  exact h

theorem L0305Shape : L0305Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0305Hlo : ∀ i, ((L0305Lo i).toQ : ℝ) ≤ ((L0305Cq i).toQ : ℝ) := by
  intro i
  have h : (L0305Lo i).toQ ≤ (L0305Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0305Hhi : ∀ i, ((L0305Cq i).toQ : ℝ) ≤ ((L0305Hi i).toQ : ℝ) := by
  intro i
  have h : (L0305Cq i).toQ ≤ (L0305Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0305Hwlo : ∀ i, ((L0305Cq i).toQ : ℝ) - ((L0305Lo i).toQ : ℝ) ≤ ((L0305Wq i).toQ : ℝ) := by
  intro i
  have h : (L0305Cq i).toQ - (L0305Lo i).toQ ≤ (L0305Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0305Hwhi : ∀ i, ((L0305Hi i).toQ : ℝ) - ((L0305Cq i).toQ : ℝ) ≤ ((L0305Wq i).toQ : ℝ) := by
  intro i
  have h : (L0305Hi i).toQ - (L0305Cq i).toQ ≤ (L0305Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0305Ctx : NLCtx L0305Cert :=
  mkCtx L0305Cert L0305Hlo L0305Hhi L0305Hwlo L0305Hwhi

/-- **The packed terminal accepts `L0305`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0305Term : pCheckTerm L0305W L0305Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0305TermPos : ∀ x ∈ L0305Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0305Ctx) L0305W_le L0305W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0305Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0305Shape pshapes_len)
    L0305Shape hpos hfoldPS L0305Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0305Bank {x : Fin 6 → ℝ} (hx : x ∈ L0305Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0305TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0306 -/

def L0306Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0306Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0306Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0306Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0306Cert : NLICert6 := mkRad2Cert L0306Lo L0306Hi L0306Cq L0306Wq

def L0306W : Fin 6 → PInt := rad2W L0306Cert

theorem L0306W_le : ∀ i, (L0306Cert.wq i).toQ ≤ (L0306W i).toQ := rad2W_le _

theorem L0306W_nonneg : ∀ i, 0 ≤ (L0306Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0306Wq i).toQ := by fin_cases i <;> norm_num [L0306Wq, QR.toQ]
  exact h

theorem L0306Shape : L0306Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0306Hlo : ∀ i, ((L0306Lo i).toQ : ℝ) ≤ ((L0306Cq i).toQ : ℝ) := by
  intro i
  have h : (L0306Lo i).toQ ≤ (L0306Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0306Hhi : ∀ i, ((L0306Cq i).toQ : ℝ) ≤ ((L0306Hi i).toQ : ℝ) := by
  intro i
  have h : (L0306Cq i).toQ ≤ (L0306Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0306Hwlo : ∀ i, ((L0306Cq i).toQ : ℝ) - ((L0306Lo i).toQ : ℝ) ≤ ((L0306Wq i).toQ : ℝ) := by
  intro i
  have h : (L0306Cq i).toQ - (L0306Lo i).toQ ≤ (L0306Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0306Hwhi : ∀ i, ((L0306Hi i).toQ : ℝ) - ((L0306Cq i).toQ : ℝ) ≤ ((L0306Wq i).toQ : ℝ) := by
  intro i
  have h : (L0306Hi i).toQ - (L0306Cq i).toQ ≤ (L0306Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0306Ctx : NLCtx L0306Cert :=
  mkCtx L0306Cert L0306Hlo L0306Hhi L0306Hwlo L0306Hwhi

/-- **The packed terminal accepts `L0306`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0306Term : pCheckTerm L0306W L0306Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0306TermPos : ∀ x ∈ L0306Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0306Ctx) L0306W_le L0306W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0306Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0306Shape pshapes_len)
    L0306Shape hpos hfoldPS L0306Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0306Bank {x : Fin 6 → ℝ} (hx : x ∈ L0306Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0306TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0307 -/

def L0307Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0307Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0307Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0307Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0307Cert : NLICert6 := mkRad2Cert L0307Lo L0307Hi L0307Cq L0307Wq

def L0307W : Fin 6 → PInt := rad2W L0307Cert

theorem L0307W_le : ∀ i, (L0307Cert.wq i).toQ ≤ (L0307W i).toQ := rad2W_le _

theorem L0307W_nonneg : ∀ i, 0 ≤ (L0307Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0307Wq i).toQ := by fin_cases i <;> norm_num [L0307Wq, QR.toQ]
  exact h

theorem L0307Shape : L0307Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0307Hlo : ∀ i, ((L0307Lo i).toQ : ℝ) ≤ ((L0307Cq i).toQ : ℝ) := by
  intro i
  have h : (L0307Lo i).toQ ≤ (L0307Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0307Hhi : ∀ i, ((L0307Cq i).toQ : ℝ) ≤ ((L0307Hi i).toQ : ℝ) := by
  intro i
  have h : (L0307Cq i).toQ ≤ (L0307Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0307Hwlo : ∀ i, ((L0307Cq i).toQ : ℝ) - ((L0307Lo i).toQ : ℝ) ≤ ((L0307Wq i).toQ : ℝ) := by
  intro i
  have h : (L0307Cq i).toQ - (L0307Lo i).toQ ≤ (L0307Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0307Hwhi : ∀ i, ((L0307Hi i).toQ : ℝ) - ((L0307Cq i).toQ : ℝ) ≤ ((L0307Wq i).toQ : ℝ) := by
  intro i
  have h : (L0307Hi i).toQ - (L0307Cq i).toQ ≤ (L0307Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0307Ctx : NLCtx L0307Cert :=
  mkCtx L0307Cert L0307Hlo L0307Hhi L0307Hwlo L0307Hwhi

/-- **The packed terminal accepts `L0307`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0307Term : pCheckTerm L0307W L0307Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0307TermPos : ∀ x ∈ L0307Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0307Ctx) L0307W_le L0307W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0307Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0307Shape pshapes_len)
    L0307Shape hpos hfoldPS L0307Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0307Bank {x : Fin 6 → ℝ} (hx : x ∈ L0307Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0307TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0308 -/

def L0308Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0308Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0308Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0308Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0308Cert : NLICert6 := mkRad2Cert L0308Lo L0308Hi L0308Cq L0308Wq

def L0308W : Fin 6 → PInt := rad2W L0308Cert

theorem L0308W_le : ∀ i, (L0308Cert.wq i).toQ ≤ (L0308W i).toQ := rad2W_le _

theorem L0308W_nonneg : ∀ i, 0 ≤ (L0308Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0308Wq i).toQ := by fin_cases i <;> norm_num [L0308Wq, QR.toQ]
  exact h

theorem L0308Shape : L0308Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0308Hlo : ∀ i, ((L0308Lo i).toQ : ℝ) ≤ ((L0308Cq i).toQ : ℝ) := by
  intro i
  have h : (L0308Lo i).toQ ≤ (L0308Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0308Hhi : ∀ i, ((L0308Cq i).toQ : ℝ) ≤ ((L0308Hi i).toQ : ℝ) := by
  intro i
  have h : (L0308Cq i).toQ ≤ (L0308Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0308Hwlo : ∀ i, ((L0308Cq i).toQ : ℝ) - ((L0308Lo i).toQ : ℝ) ≤ ((L0308Wq i).toQ : ℝ) := by
  intro i
  have h : (L0308Cq i).toQ - (L0308Lo i).toQ ≤ (L0308Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0308Hwhi : ∀ i, ((L0308Hi i).toQ : ℝ) - ((L0308Cq i).toQ : ℝ) ≤ ((L0308Wq i).toQ : ℝ) := by
  intro i
  have h : (L0308Hi i).toQ - (L0308Cq i).toQ ≤ (L0308Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0308Ctx : NLCtx L0308Cert :=
  mkCtx L0308Cert L0308Hlo L0308Hhi L0308Hwlo L0308Hwhi

/-- **The packed terminal accepts `L0308`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0308Term : pCheckTerm L0308W L0308Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0308TermPos : ∀ x ∈ L0308Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0308Ctx) L0308W_le L0308W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0308Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0308Shape pshapes_len)
    L0308Shape hpos hfoldPS L0308Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0308Bank {x : Fin 6 → ℝ} (hx : x ∈ L0308Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0308TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0309 -/

def L0309Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0309Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0309Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0309Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0309Cert : NLICert6 := mkRad2Cert L0309Lo L0309Hi L0309Cq L0309Wq

def L0309W : Fin 6 → PInt := rad2W L0309Cert

theorem L0309W_le : ∀ i, (L0309Cert.wq i).toQ ≤ (L0309W i).toQ := rad2W_le _

theorem L0309W_nonneg : ∀ i, 0 ≤ (L0309Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0309Wq i).toQ := by fin_cases i <;> norm_num [L0309Wq, QR.toQ]
  exact h

theorem L0309Shape : L0309Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0309Hlo : ∀ i, ((L0309Lo i).toQ : ℝ) ≤ ((L0309Cq i).toQ : ℝ) := by
  intro i
  have h : (L0309Lo i).toQ ≤ (L0309Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0309Hhi : ∀ i, ((L0309Cq i).toQ : ℝ) ≤ ((L0309Hi i).toQ : ℝ) := by
  intro i
  have h : (L0309Cq i).toQ ≤ (L0309Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0309Hwlo : ∀ i, ((L0309Cq i).toQ : ℝ) - ((L0309Lo i).toQ : ℝ) ≤ ((L0309Wq i).toQ : ℝ) := by
  intro i
  have h : (L0309Cq i).toQ - (L0309Lo i).toQ ≤ (L0309Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0309Hwhi : ∀ i, ((L0309Hi i).toQ : ℝ) - ((L0309Cq i).toQ : ℝ) ≤ ((L0309Wq i).toQ : ℝ) := by
  intro i
  have h : (L0309Hi i).toQ - (L0309Cq i).toQ ≤ (L0309Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0309Ctx : NLCtx L0309Cert :=
  mkCtx L0309Cert L0309Hlo L0309Hhi L0309Hwlo L0309Hwhi

/-- **The packed terminal accepts `L0309`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0309Term : pCheckTerm L0309W L0309Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0309TermPos : ∀ x ∈ L0309Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0309Ctx) L0309W_le L0309W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0309Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0309Shape pshapes_len)
    L0309Shape hpos hfoldPS L0309Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0309Bank {x : Fin 6 → ℝ} (hx : x ∈ L0309Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0309TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0310 -/

def L0310Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0310Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0310Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0310Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0310Cert : NLICert6 := mkRad2Cert L0310Lo L0310Hi L0310Cq L0310Wq

def L0310W : Fin 6 → PInt := rad2W L0310Cert

theorem L0310W_le : ∀ i, (L0310Cert.wq i).toQ ≤ (L0310W i).toQ := rad2W_le _

theorem L0310W_nonneg : ∀ i, 0 ≤ (L0310Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0310Wq i).toQ := by fin_cases i <;> norm_num [L0310Wq, QR.toQ]
  exact h

theorem L0310Shape : L0310Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0310Hlo : ∀ i, ((L0310Lo i).toQ : ℝ) ≤ ((L0310Cq i).toQ : ℝ) := by
  intro i
  have h : (L0310Lo i).toQ ≤ (L0310Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0310Hhi : ∀ i, ((L0310Cq i).toQ : ℝ) ≤ ((L0310Hi i).toQ : ℝ) := by
  intro i
  have h : (L0310Cq i).toQ ≤ (L0310Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0310Hwlo : ∀ i, ((L0310Cq i).toQ : ℝ) - ((L0310Lo i).toQ : ℝ) ≤ ((L0310Wq i).toQ : ℝ) := by
  intro i
  have h : (L0310Cq i).toQ - (L0310Lo i).toQ ≤ (L0310Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0310Hwhi : ∀ i, ((L0310Hi i).toQ : ℝ) - ((L0310Cq i).toQ : ℝ) ≤ ((L0310Wq i).toQ : ℝ) := by
  intro i
  have h : (L0310Hi i).toQ - (L0310Cq i).toQ ≤ (L0310Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0310Ctx : NLCtx L0310Cert :=
  mkCtx L0310Cert L0310Hlo L0310Hhi L0310Hwlo L0310Hwhi

/-- **The packed terminal accepts `L0310`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0310Term : pCheckTerm L0310W L0310Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0310TermPos : ∀ x ∈ L0310Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0310Ctx) L0310W_le L0310W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0310Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0310Shape pshapes_len)
    L0310Shape hpos hfoldPS L0310Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0310Bank {x : Fin 6 → ℝ} (hx : x ∈ L0310Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0310TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0311 -/

def L0311Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0311Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0311Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0311Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0311Cert : NLICert6 := mkRad2Cert L0311Lo L0311Hi L0311Cq L0311Wq

def L0311W : Fin 6 → PInt := rad2W L0311Cert

theorem L0311W_le : ∀ i, (L0311Cert.wq i).toQ ≤ (L0311W i).toQ := rad2W_le _

theorem L0311W_nonneg : ∀ i, 0 ≤ (L0311Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0311Wq i).toQ := by fin_cases i <;> norm_num [L0311Wq, QR.toQ]
  exact h

theorem L0311Shape : L0311Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0311Hlo : ∀ i, ((L0311Lo i).toQ : ℝ) ≤ ((L0311Cq i).toQ : ℝ) := by
  intro i
  have h : (L0311Lo i).toQ ≤ (L0311Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0311Hhi : ∀ i, ((L0311Cq i).toQ : ℝ) ≤ ((L0311Hi i).toQ : ℝ) := by
  intro i
  have h : (L0311Cq i).toQ ≤ (L0311Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0311Hwlo : ∀ i, ((L0311Cq i).toQ : ℝ) - ((L0311Lo i).toQ : ℝ) ≤ ((L0311Wq i).toQ : ℝ) := by
  intro i
  have h : (L0311Cq i).toQ - (L0311Lo i).toQ ≤ (L0311Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0311Hwhi : ∀ i, ((L0311Hi i).toQ : ℝ) - ((L0311Cq i).toQ : ℝ) ≤ ((L0311Wq i).toQ : ℝ) := by
  intro i
  have h : (L0311Hi i).toQ - (L0311Cq i).toQ ≤ (L0311Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0311Ctx : NLCtx L0311Cert :=
  mkCtx L0311Cert L0311Hlo L0311Hhi L0311Hwlo L0311Hwhi

/-- **The packed terminal accepts `L0311`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0311Term : pCheckTerm L0311W L0311Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0311TermPos : ∀ x ∈ L0311Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0311Ctx) L0311W_le L0311W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0311Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0311Shape pshapes_len)
    L0311Shape hpos hfoldPS L0311Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0311Bank {x : Fin 6 → ℝ} (hx : x ∈ L0311Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0311TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0312 -/

def L0312Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0312Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0312Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0312Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0312Cert : NLICert6 := mkRad2Cert L0312Lo L0312Hi L0312Cq L0312Wq

def L0312W : Fin 6 → PInt := rad2W L0312Cert

theorem L0312W_le : ∀ i, (L0312Cert.wq i).toQ ≤ (L0312W i).toQ := rad2W_le _

theorem L0312W_nonneg : ∀ i, 0 ≤ (L0312Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0312Wq i).toQ := by fin_cases i <;> norm_num [L0312Wq, QR.toQ]
  exact h

theorem L0312Shape : L0312Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0312Hlo : ∀ i, ((L0312Lo i).toQ : ℝ) ≤ ((L0312Cq i).toQ : ℝ) := by
  intro i
  have h : (L0312Lo i).toQ ≤ (L0312Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0312Hhi : ∀ i, ((L0312Cq i).toQ : ℝ) ≤ ((L0312Hi i).toQ : ℝ) := by
  intro i
  have h : (L0312Cq i).toQ ≤ (L0312Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0312Hwlo : ∀ i, ((L0312Cq i).toQ : ℝ) - ((L0312Lo i).toQ : ℝ) ≤ ((L0312Wq i).toQ : ℝ) := by
  intro i
  have h : (L0312Cq i).toQ - (L0312Lo i).toQ ≤ (L0312Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0312Hwhi : ∀ i, ((L0312Hi i).toQ : ℝ) - ((L0312Cq i).toQ : ℝ) ≤ ((L0312Wq i).toQ : ℝ) := by
  intro i
  have h : (L0312Hi i).toQ - (L0312Cq i).toQ ≤ (L0312Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0312Ctx : NLCtx L0312Cert :=
  mkCtx L0312Cert L0312Hlo L0312Hhi L0312Hwlo L0312Hwhi

/-- **The packed terminal accepts `L0312`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0312Term : pCheckTerm L0312W L0312Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0312TermPos : ∀ x ∈ L0312Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0312Ctx) L0312W_le L0312W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0312Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0312Shape pshapes_len)
    L0312Shape hpos hfoldPS L0312Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0312Bank {x : Fin 6 → ℝ} (hx : x ∈ L0312Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0312TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0313 -/

def L0313Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0313Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0313Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0313Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0313Cert : NLICert6 := mkRad2Cert L0313Lo L0313Hi L0313Cq L0313Wq

def L0313W : Fin 6 → PInt := rad2W L0313Cert

theorem L0313W_le : ∀ i, (L0313Cert.wq i).toQ ≤ (L0313W i).toQ := rad2W_le _

theorem L0313W_nonneg : ∀ i, 0 ≤ (L0313Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0313Wq i).toQ := by fin_cases i <;> norm_num [L0313Wq, QR.toQ]
  exact h

theorem L0313Shape : L0313Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0313Hlo : ∀ i, ((L0313Lo i).toQ : ℝ) ≤ ((L0313Cq i).toQ : ℝ) := by
  intro i
  have h : (L0313Lo i).toQ ≤ (L0313Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0313Hhi : ∀ i, ((L0313Cq i).toQ : ℝ) ≤ ((L0313Hi i).toQ : ℝ) := by
  intro i
  have h : (L0313Cq i).toQ ≤ (L0313Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0313Hwlo : ∀ i, ((L0313Cq i).toQ : ℝ) - ((L0313Lo i).toQ : ℝ) ≤ ((L0313Wq i).toQ : ℝ) := by
  intro i
  have h : (L0313Cq i).toQ - (L0313Lo i).toQ ≤ (L0313Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0313Hwhi : ∀ i, ((L0313Hi i).toQ : ℝ) - ((L0313Cq i).toQ : ℝ) ≤ ((L0313Wq i).toQ : ℝ) := by
  intro i
  have h : (L0313Hi i).toQ - (L0313Cq i).toQ ≤ (L0313Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0313Ctx : NLCtx L0313Cert :=
  mkCtx L0313Cert L0313Hlo L0313Hhi L0313Hwlo L0313Hwhi

/-- **The packed terminal accepts `L0313`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0313Term : pCheckTerm L0313W L0313Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0313TermPos : ∀ x ∈ L0313Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0313Ctx) L0313W_le L0313W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0313Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0313Shape pshapes_len)
    L0313Shape hpos hfoldPS L0313Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0313Bank {x : Fin 6 → ℝ} (hx : x ∈ L0313Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0313TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0314 -/

def L0314Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0314Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0314Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0314Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0314Cert : NLICert6 := mkRad2Cert L0314Lo L0314Hi L0314Cq L0314Wq

def L0314W : Fin 6 → PInt := rad2W L0314Cert

theorem L0314W_le : ∀ i, (L0314Cert.wq i).toQ ≤ (L0314W i).toQ := rad2W_le _

theorem L0314W_nonneg : ∀ i, 0 ≤ (L0314Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0314Wq i).toQ := by fin_cases i <;> norm_num [L0314Wq, QR.toQ]
  exact h

theorem L0314Shape : L0314Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0314Hlo : ∀ i, ((L0314Lo i).toQ : ℝ) ≤ ((L0314Cq i).toQ : ℝ) := by
  intro i
  have h : (L0314Lo i).toQ ≤ (L0314Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0314Hhi : ∀ i, ((L0314Cq i).toQ : ℝ) ≤ ((L0314Hi i).toQ : ℝ) := by
  intro i
  have h : (L0314Cq i).toQ ≤ (L0314Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0314Hwlo : ∀ i, ((L0314Cq i).toQ : ℝ) - ((L0314Lo i).toQ : ℝ) ≤ ((L0314Wq i).toQ : ℝ) := by
  intro i
  have h : (L0314Cq i).toQ - (L0314Lo i).toQ ≤ (L0314Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0314Hwhi : ∀ i, ((L0314Hi i).toQ : ℝ) - ((L0314Cq i).toQ : ℝ) ≤ ((L0314Wq i).toQ : ℝ) := by
  intro i
  have h : (L0314Hi i).toQ - (L0314Cq i).toQ ≤ (L0314Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0314Ctx : NLCtx L0314Cert :=
  mkCtx L0314Cert L0314Hlo L0314Hhi L0314Hwlo L0314Hwhi

/-- **The packed terminal accepts `L0314`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0314Term : pCheckTerm L0314W L0314Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0314TermPos : ∀ x ∈ L0314Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0314Ctx) L0314W_le L0314W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0314Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0314Shape pshapes_len)
    L0314Shape hpos hfoldPS L0314Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0314Bank {x : Fin 6 → ℝ} (hx : x ∈ L0314Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0314TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0315 -/

def L0315Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0315Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0315Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0315Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0315Cert : NLICert6 := mkRad2Cert L0315Lo L0315Hi L0315Cq L0315Wq

def L0315W : Fin 6 → PInt := rad2W L0315Cert

theorem L0315W_le : ∀ i, (L0315Cert.wq i).toQ ≤ (L0315W i).toQ := rad2W_le _

theorem L0315W_nonneg : ∀ i, 0 ≤ (L0315Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0315Wq i).toQ := by fin_cases i <;> norm_num [L0315Wq, QR.toQ]
  exact h

theorem L0315Shape : L0315Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0315Hlo : ∀ i, ((L0315Lo i).toQ : ℝ) ≤ ((L0315Cq i).toQ : ℝ) := by
  intro i
  have h : (L0315Lo i).toQ ≤ (L0315Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0315Hhi : ∀ i, ((L0315Cq i).toQ : ℝ) ≤ ((L0315Hi i).toQ : ℝ) := by
  intro i
  have h : (L0315Cq i).toQ ≤ (L0315Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0315Hwlo : ∀ i, ((L0315Cq i).toQ : ℝ) - ((L0315Lo i).toQ : ℝ) ≤ ((L0315Wq i).toQ : ℝ) := by
  intro i
  have h : (L0315Cq i).toQ - (L0315Lo i).toQ ≤ (L0315Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0315Hwhi : ∀ i, ((L0315Hi i).toQ : ℝ) - ((L0315Cq i).toQ : ℝ) ≤ ((L0315Wq i).toQ : ℝ) := by
  intro i
  have h : (L0315Hi i).toQ - (L0315Cq i).toQ ≤ (L0315Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0315Ctx : NLCtx L0315Cert :=
  mkCtx L0315Cert L0315Hlo L0315Hhi L0315Hwlo L0315Hwhi

/-- **The packed terminal accepts `L0315`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0315Term : pCheckTerm L0315W L0315Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0315TermPos : ∀ x ∈ L0315Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0315Ctx) L0315W_le L0315W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0315Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0315Shape pshapes_len)
    L0315Shape hpos hfoldPS L0315Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0315Bank {x : Fin 6 → ℝ} (hx : x ∈ L0315Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0315TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0316 -/

def L0316Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0316Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0316Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0316Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0316Cert : NLICert6 := mkRad2Cert L0316Lo L0316Hi L0316Cq L0316Wq

def L0316W : Fin 6 → PInt := rad2W L0316Cert

theorem L0316W_le : ∀ i, (L0316Cert.wq i).toQ ≤ (L0316W i).toQ := rad2W_le _

theorem L0316W_nonneg : ∀ i, 0 ≤ (L0316Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0316Wq i).toQ := by fin_cases i <;> norm_num [L0316Wq, QR.toQ]
  exact h

theorem L0316Shape : L0316Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0316Hlo : ∀ i, ((L0316Lo i).toQ : ℝ) ≤ ((L0316Cq i).toQ : ℝ) := by
  intro i
  have h : (L0316Lo i).toQ ≤ (L0316Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0316Hhi : ∀ i, ((L0316Cq i).toQ : ℝ) ≤ ((L0316Hi i).toQ : ℝ) := by
  intro i
  have h : (L0316Cq i).toQ ≤ (L0316Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0316Hwlo : ∀ i, ((L0316Cq i).toQ : ℝ) - ((L0316Lo i).toQ : ℝ) ≤ ((L0316Wq i).toQ : ℝ) := by
  intro i
  have h : (L0316Cq i).toQ - (L0316Lo i).toQ ≤ (L0316Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0316Hwhi : ∀ i, ((L0316Hi i).toQ : ℝ) - ((L0316Cq i).toQ : ℝ) ≤ ((L0316Wq i).toQ : ℝ) := by
  intro i
  have h : (L0316Hi i).toQ - (L0316Cq i).toQ ≤ (L0316Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0316Ctx : NLCtx L0316Cert :=
  mkCtx L0316Cert L0316Hlo L0316Hhi L0316Hwlo L0316Hwhi

/-- **The packed terminal accepts `L0316`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0316Term : pCheckTerm L0316W L0316Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0316TermPos : ∀ x ∈ L0316Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0316Ctx) L0316W_le L0316W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0316Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0316Shape pshapes_len)
    L0316Shape hpos hfoldPS L0316Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0316Bank {x : Fin 6 → ℝ} (hx : x ∈ L0316Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0316TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0317 -/

def L0317Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0317Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0317Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0317Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0317Cert : NLICert6 := mkRad2Cert L0317Lo L0317Hi L0317Cq L0317Wq

def L0317W : Fin 6 → PInt := rad2W L0317Cert

theorem L0317W_le : ∀ i, (L0317Cert.wq i).toQ ≤ (L0317W i).toQ := rad2W_le _

theorem L0317W_nonneg : ∀ i, 0 ≤ (L0317Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0317Wq i).toQ := by fin_cases i <;> norm_num [L0317Wq, QR.toQ]
  exact h

theorem L0317Shape : L0317Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0317Hlo : ∀ i, ((L0317Lo i).toQ : ℝ) ≤ ((L0317Cq i).toQ : ℝ) := by
  intro i
  have h : (L0317Lo i).toQ ≤ (L0317Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0317Hhi : ∀ i, ((L0317Cq i).toQ : ℝ) ≤ ((L0317Hi i).toQ : ℝ) := by
  intro i
  have h : (L0317Cq i).toQ ≤ (L0317Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0317Hwlo : ∀ i, ((L0317Cq i).toQ : ℝ) - ((L0317Lo i).toQ : ℝ) ≤ ((L0317Wq i).toQ : ℝ) := by
  intro i
  have h : (L0317Cq i).toQ - (L0317Lo i).toQ ≤ (L0317Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0317Hwhi : ∀ i, ((L0317Hi i).toQ : ℝ) - ((L0317Cq i).toQ : ℝ) ≤ ((L0317Wq i).toQ : ℝ) := by
  intro i
  have h : (L0317Hi i).toQ - (L0317Cq i).toQ ≤ (L0317Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0317Ctx : NLCtx L0317Cert :=
  mkCtx L0317Cert L0317Hlo L0317Hhi L0317Hwlo L0317Hwhi

/-- **The packed terminal accepts `L0317`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0317Term : pCheckTerm L0317W L0317Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0317TermPos : ∀ x ∈ L0317Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0317Ctx) L0317W_le L0317W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0317Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0317Shape pshapes_len)
    L0317Shape hpos hfoldPS L0317Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0317Bank {x : Fin 6 → ℝ} (hx : x ∈ L0317Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0317TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0318 -/

def L0318Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0318Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0318Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0318Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0318Cert : NLICert6 := mkRad2Cert L0318Lo L0318Hi L0318Cq L0318Wq

def L0318W : Fin 6 → PInt := rad2W L0318Cert

theorem L0318W_le : ∀ i, (L0318Cert.wq i).toQ ≤ (L0318W i).toQ := rad2W_le _

theorem L0318W_nonneg : ∀ i, 0 ≤ (L0318Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0318Wq i).toQ := by fin_cases i <;> norm_num [L0318Wq, QR.toQ]
  exact h

theorem L0318Shape : L0318Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0318Hlo : ∀ i, ((L0318Lo i).toQ : ℝ) ≤ ((L0318Cq i).toQ : ℝ) := by
  intro i
  have h : (L0318Lo i).toQ ≤ (L0318Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0318Hhi : ∀ i, ((L0318Cq i).toQ : ℝ) ≤ ((L0318Hi i).toQ : ℝ) := by
  intro i
  have h : (L0318Cq i).toQ ≤ (L0318Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0318Hwlo : ∀ i, ((L0318Cq i).toQ : ℝ) - ((L0318Lo i).toQ : ℝ) ≤ ((L0318Wq i).toQ : ℝ) := by
  intro i
  have h : (L0318Cq i).toQ - (L0318Lo i).toQ ≤ (L0318Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0318Hwhi : ∀ i, ((L0318Hi i).toQ : ℝ) - ((L0318Cq i).toQ : ℝ) ≤ ((L0318Wq i).toQ : ℝ) := by
  intro i
  have h : (L0318Hi i).toQ - (L0318Cq i).toQ ≤ (L0318Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0318Ctx : NLCtx L0318Cert :=
  mkCtx L0318Cert L0318Hlo L0318Hhi L0318Hwlo L0318Hwhi

/-- **The packed terminal accepts `L0318`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0318Term : pCheckTerm L0318W L0318Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0318TermPos : ∀ x ∈ L0318Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0318Ctx) L0318W_le L0318W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0318Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0318Shape pshapes_len)
    L0318Shape hpos hfoldPS L0318Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0318Bank {x : Fin 6 → ℝ} (hx : x ∈ L0318Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0318TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0319 -/

def L0319Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0319Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0319Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0319Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0319Cert : NLICert6 := mkRad2Cert L0319Lo L0319Hi L0319Cq L0319Wq

def L0319W : Fin 6 → PInt := rad2W L0319Cert

theorem L0319W_le : ∀ i, (L0319Cert.wq i).toQ ≤ (L0319W i).toQ := rad2W_le _

theorem L0319W_nonneg : ∀ i, 0 ≤ (L0319Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0319Wq i).toQ := by fin_cases i <;> norm_num [L0319Wq, QR.toQ]
  exact h

theorem L0319Shape : L0319Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0319Hlo : ∀ i, ((L0319Lo i).toQ : ℝ) ≤ ((L0319Cq i).toQ : ℝ) := by
  intro i
  have h : (L0319Lo i).toQ ≤ (L0319Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0319Hhi : ∀ i, ((L0319Cq i).toQ : ℝ) ≤ ((L0319Hi i).toQ : ℝ) := by
  intro i
  have h : (L0319Cq i).toQ ≤ (L0319Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0319Hwlo : ∀ i, ((L0319Cq i).toQ : ℝ) - ((L0319Lo i).toQ : ℝ) ≤ ((L0319Wq i).toQ : ℝ) := by
  intro i
  have h : (L0319Cq i).toQ - (L0319Lo i).toQ ≤ (L0319Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0319Hwhi : ∀ i, ((L0319Hi i).toQ : ℝ) - ((L0319Cq i).toQ : ℝ) ≤ ((L0319Wq i).toQ : ℝ) := by
  intro i
  have h : (L0319Hi i).toQ - (L0319Cq i).toQ ≤ (L0319Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0319Ctx : NLCtx L0319Cert :=
  mkCtx L0319Cert L0319Hlo L0319Hhi L0319Hwlo L0319Hwhi

/-- **The packed terminal accepts `L0319`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0319Term : pCheckTerm L0319W L0319Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0319TermPos : ∀ x ∈ L0319Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0319Ctx) L0319W_le L0319W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0319Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0319Shape pshapes_len)
    L0319Shape hpos hfoldPS L0319Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0319Bank {x : Fin 6 → ℝ} (hx : x ∈ L0319Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0319TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
