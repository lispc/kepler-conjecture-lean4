/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_152 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2432 -/

def L2432Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2432Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2432Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2432Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2432Cert : NLICert6 := mkRad2Cert L2432Lo L2432Hi L2432Cq L2432Wq

def L2432W : Fin 6 → PInt := rad2W L2432Cert

theorem L2432W_le : ∀ i, (L2432Cert.wq i).toQ ≤ (L2432W i).toQ := rad2W_le _

theorem L2432W_nonneg : ∀ i, 0 ≤ (L2432Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2432Wq i).toQ := by fin_cases i <;> norm_num [L2432Wq, QR.toQ]
  exact h

theorem L2432Shape : L2432Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2432Hlo : ∀ i, ((L2432Lo i).toQ : ℝ) ≤ ((L2432Cq i).toQ : ℝ) := by
  intro i
  have h : (L2432Lo i).toQ ≤ (L2432Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2432Hhi : ∀ i, ((L2432Cq i).toQ : ℝ) ≤ ((L2432Hi i).toQ : ℝ) := by
  intro i
  have h : (L2432Cq i).toQ ≤ (L2432Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2432Hwlo : ∀ i, ((L2432Cq i).toQ : ℝ) - ((L2432Lo i).toQ : ℝ) ≤ ((L2432Wq i).toQ : ℝ) := by
  intro i
  have h : (L2432Cq i).toQ - (L2432Lo i).toQ ≤ (L2432Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2432Hwhi : ∀ i, ((L2432Hi i).toQ : ℝ) - ((L2432Cq i).toQ : ℝ) ≤ ((L2432Wq i).toQ : ℝ) := by
  intro i
  have h : (L2432Hi i).toQ - (L2432Cq i).toQ ≤ (L2432Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2432Ctx : NLCtx L2432Cert :=
  mkCtx L2432Cert L2432Hlo L2432Hhi L2432Hwlo L2432Hwhi

/-- **The packed terminal accepts `L2432`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2432Term : pCheckTerm L2432W L2432Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2432TermPos : ∀ x ∈ L2432Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2432Ctx) L2432W_le L2432W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2432Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2432Shape pshapes_len)
    L2432Shape hpos hfoldPS L2432Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2432Bank {x : Fin 6 → ℝ} (hx : x ∈ L2432Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2432TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2433 -/

def L2433Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2433Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2433Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2433Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2433Cert : NLICert6 := mkRad2Cert L2433Lo L2433Hi L2433Cq L2433Wq

def L2433W : Fin 6 → PInt := rad2W L2433Cert

theorem L2433W_le : ∀ i, (L2433Cert.wq i).toQ ≤ (L2433W i).toQ := rad2W_le _

theorem L2433W_nonneg : ∀ i, 0 ≤ (L2433Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2433Wq i).toQ := by fin_cases i <;> norm_num [L2433Wq, QR.toQ]
  exact h

theorem L2433Shape : L2433Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2433Hlo : ∀ i, ((L2433Lo i).toQ : ℝ) ≤ ((L2433Cq i).toQ : ℝ) := by
  intro i
  have h : (L2433Lo i).toQ ≤ (L2433Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2433Hhi : ∀ i, ((L2433Cq i).toQ : ℝ) ≤ ((L2433Hi i).toQ : ℝ) := by
  intro i
  have h : (L2433Cq i).toQ ≤ (L2433Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2433Hwlo : ∀ i, ((L2433Cq i).toQ : ℝ) - ((L2433Lo i).toQ : ℝ) ≤ ((L2433Wq i).toQ : ℝ) := by
  intro i
  have h : (L2433Cq i).toQ - (L2433Lo i).toQ ≤ (L2433Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2433Hwhi : ∀ i, ((L2433Hi i).toQ : ℝ) - ((L2433Cq i).toQ : ℝ) ≤ ((L2433Wq i).toQ : ℝ) := by
  intro i
  have h : (L2433Hi i).toQ - (L2433Cq i).toQ ≤ (L2433Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2433Ctx : NLCtx L2433Cert :=
  mkCtx L2433Cert L2433Hlo L2433Hhi L2433Hwlo L2433Hwhi

/-- **The packed terminal accepts `L2433`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2433Term : pCheckTerm L2433W L2433Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2433TermPos : ∀ x ∈ L2433Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2433Ctx) L2433W_le L2433W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2433Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2433Shape pshapes_len)
    L2433Shape hpos hfoldPS L2433Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2433Bank {x : Fin 6 → ℝ} (hx : x ∈ L2433Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2433TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2434 -/

def L2434Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2434Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2434Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2434Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2434Cert : NLICert6 := mkRad2Cert L2434Lo L2434Hi L2434Cq L2434Wq

def L2434W : Fin 6 → PInt := rad2W L2434Cert

theorem L2434W_le : ∀ i, (L2434Cert.wq i).toQ ≤ (L2434W i).toQ := rad2W_le _

theorem L2434W_nonneg : ∀ i, 0 ≤ (L2434Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2434Wq i).toQ := by fin_cases i <;> norm_num [L2434Wq, QR.toQ]
  exact h

theorem L2434Shape : L2434Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2434Hlo : ∀ i, ((L2434Lo i).toQ : ℝ) ≤ ((L2434Cq i).toQ : ℝ) := by
  intro i
  have h : (L2434Lo i).toQ ≤ (L2434Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2434Hhi : ∀ i, ((L2434Cq i).toQ : ℝ) ≤ ((L2434Hi i).toQ : ℝ) := by
  intro i
  have h : (L2434Cq i).toQ ≤ (L2434Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2434Hwlo : ∀ i, ((L2434Cq i).toQ : ℝ) - ((L2434Lo i).toQ : ℝ) ≤ ((L2434Wq i).toQ : ℝ) := by
  intro i
  have h : (L2434Cq i).toQ - (L2434Lo i).toQ ≤ (L2434Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2434Hwhi : ∀ i, ((L2434Hi i).toQ : ℝ) - ((L2434Cq i).toQ : ℝ) ≤ ((L2434Wq i).toQ : ℝ) := by
  intro i
  have h : (L2434Hi i).toQ - (L2434Cq i).toQ ≤ (L2434Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2434Ctx : NLCtx L2434Cert :=
  mkCtx L2434Cert L2434Hlo L2434Hhi L2434Hwlo L2434Hwhi

/-- **The packed terminal accepts `L2434`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2434Term : pCheckTerm L2434W L2434Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2434TermPos : ∀ x ∈ L2434Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2434Ctx) L2434W_le L2434W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2434Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2434Shape pshapes_len)
    L2434Shape hpos hfoldPS L2434Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2434Bank {x : Fin 6 → ℝ} (hx : x ∈ L2434Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2434TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2435 -/

def L2435Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2435Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2435Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2435Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2435Cert : NLICert6 := mkRad2Cert L2435Lo L2435Hi L2435Cq L2435Wq

def L2435W : Fin 6 → PInt := rad2W L2435Cert

theorem L2435W_le : ∀ i, (L2435Cert.wq i).toQ ≤ (L2435W i).toQ := rad2W_le _

theorem L2435W_nonneg : ∀ i, 0 ≤ (L2435Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2435Wq i).toQ := by fin_cases i <;> norm_num [L2435Wq, QR.toQ]
  exact h

theorem L2435Shape : L2435Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2435Hlo : ∀ i, ((L2435Lo i).toQ : ℝ) ≤ ((L2435Cq i).toQ : ℝ) := by
  intro i
  have h : (L2435Lo i).toQ ≤ (L2435Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2435Hhi : ∀ i, ((L2435Cq i).toQ : ℝ) ≤ ((L2435Hi i).toQ : ℝ) := by
  intro i
  have h : (L2435Cq i).toQ ≤ (L2435Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2435Hwlo : ∀ i, ((L2435Cq i).toQ : ℝ) - ((L2435Lo i).toQ : ℝ) ≤ ((L2435Wq i).toQ : ℝ) := by
  intro i
  have h : (L2435Cq i).toQ - (L2435Lo i).toQ ≤ (L2435Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2435Hwhi : ∀ i, ((L2435Hi i).toQ : ℝ) - ((L2435Cq i).toQ : ℝ) ≤ ((L2435Wq i).toQ : ℝ) := by
  intro i
  have h : (L2435Hi i).toQ - (L2435Cq i).toQ ≤ (L2435Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2435Ctx : NLCtx L2435Cert :=
  mkCtx L2435Cert L2435Hlo L2435Hhi L2435Hwlo L2435Hwhi

/-- **The packed terminal accepts `L2435`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2435Term : pCheckTerm L2435W L2435Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2435TermPos : ∀ x ∈ L2435Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2435Ctx) L2435W_le L2435W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2435Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2435Shape pshapes_len)
    L2435Shape hpos hfoldPS L2435Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2435Bank {x : Fin 6 → ℝ} (hx : x ∈ L2435Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2435TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2436 -/

def L2436Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2436Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2436Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2436Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2436Cert : NLICert6 := mkRad2Cert L2436Lo L2436Hi L2436Cq L2436Wq

def L2436W : Fin 6 → PInt := rad2W L2436Cert

theorem L2436W_le : ∀ i, (L2436Cert.wq i).toQ ≤ (L2436W i).toQ := rad2W_le _

theorem L2436W_nonneg : ∀ i, 0 ≤ (L2436Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2436Wq i).toQ := by fin_cases i <;> norm_num [L2436Wq, QR.toQ]
  exact h

theorem L2436Shape : L2436Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2436Hlo : ∀ i, ((L2436Lo i).toQ : ℝ) ≤ ((L2436Cq i).toQ : ℝ) := by
  intro i
  have h : (L2436Lo i).toQ ≤ (L2436Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2436Hhi : ∀ i, ((L2436Cq i).toQ : ℝ) ≤ ((L2436Hi i).toQ : ℝ) := by
  intro i
  have h : (L2436Cq i).toQ ≤ (L2436Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2436Hwlo : ∀ i, ((L2436Cq i).toQ : ℝ) - ((L2436Lo i).toQ : ℝ) ≤ ((L2436Wq i).toQ : ℝ) := by
  intro i
  have h : (L2436Cq i).toQ - (L2436Lo i).toQ ≤ (L2436Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2436Hwhi : ∀ i, ((L2436Hi i).toQ : ℝ) - ((L2436Cq i).toQ : ℝ) ≤ ((L2436Wq i).toQ : ℝ) := by
  intro i
  have h : (L2436Hi i).toQ - (L2436Cq i).toQ ≤ (L2436Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2436Ctx : NLCtx L2436Cert :=
  mkCtx L2436Cert L2436Hlo L2436Hhi L2436Hwlo L2436Hwhi

/-- **The packed terminal accepts `L2436`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2436Term : pCheckTerm L2436W L2436Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2436TermPos : ∀ x ∈ L2436Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2436Ctx) L2436W_le L2436W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2436Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2436Shape pshapes_len)
    L2436Shape hpos hfoldPS L2436Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2436Bank {x : Fin 6 → ℝ} (hx : x ∈ L2436Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2436TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2437 -/

def L2437Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2437Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2437Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2437Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2437Cert : NLICert6 := mkRad2Cert L2437Lo L2437Hi L2437Cq L2437Wq

def L2437W : Fin 6 → PInt := rad2W L2437Cert

theorem L2437W_le : ∀ i, (L2437Cert.wq i).toQ ≤ (L2437W i).toQ := rad2W_le _

theorem L2437W_nonneg : ∀ i, 0 ≤ (L2437Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2437Wq i).toQ := by fin_cases i <;> norm_num [L2437Wq, QR.toQ]
  exact h

theorem L2437Shape : L2437Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2437Hlo : ∀ i, ((L2437Lo i).toQ : ℝ) ≤ ((L2437Cq i).toQ : ℝ) := by
  intro i
  have h : (L2437Lo i).toQ ≤ (L2437Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2437Hhi : ∀ i, ((L2437Cq i).toQ : ℝ) ≤ ((L2437Hi i).toQ : ℝ) := by
  intro i
  have h : (L2437Cq i).toQ ≤ (L2437Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2437Hwlo : ∀ i, ((L2437Cq i).toQ : ℝ) - ((L2437Lo i).toQ : ℝ) ≤ ((L2437Wq i).toQ : ℝ) := by
  intro i
  have h : (L2437Cq i).toQ - (L2437Lo i).toQ ≤ (L2437Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2437Hwhi : ∀ i, ((L2437Hi i).toQ : ℝ) - ((L2437Cq i).toQ : ℝ) ≤ ((L2437Wq i).toQ : ℝ) := by
  intro i
  have h : (L2437Hi i).toQ - (L2437Cq i).toQ ≤ (L2437Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2437Ctx : NLCtx L2437Cert :=
  mkCtx L2437Cert L2437Hlo L2437Hhi L2437Hwlo L2437Hwhi

/-- **The packed terminal accepts `L2437`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2437Term : pCheckTerm L2437W L2437Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2437TermPos : ∀ x ∈ L2437Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2437Ctx) L2437W_le L2437W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2437Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2437Shape pshapes_len)
    L2437Shape hpos hfoldPS L2437Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2437Bank {x : Fin 6 → ℝ} (hx : x ∈ L2437Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2437TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2438 -/

def L2438Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2438Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2438Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2438Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2438Cert : NLICert6 := mkRad2Cert L2438Lo L2438Hi L2438Cq L2438Wq

def L2438W : Fin 6 → PInt := rad2W L2438Cert

theorem L2438W_le : ∀ i, (L2438Cert.wq i).toQ ≤ (L2438W i).toQ := rad2W_le _

theorem L2438W_nonneg : ∀ i, 0 ≤ (L2438Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2438Wq i).toQ := by fin_cases i <;> norm_num [L2438Wq, QR.toQ]
  exact h

theorem L2438Shape : L2438Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2438Hlo : ∀ i, ((L2438Lo i).toQ : ℝ) ≤ ((L2438Cq i).toQ : ℝ) := by
  intro i
  have h : (L2438Lo i).toQ ≤ (L2438Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2438Hhi : ∀ i, ((L2438Cq i).toQ : ℝ) ≤ ((L2438Hi i).toQ : ℝ) := by
  intro i
  have h : (L2438Cq i).toQ ≤ (L2438Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2438Hwlo : ∀ i, ((L2438Cq i).toQ : ℝ) - ((L2438Lo i).toQ : ℝ) ≤ ((L2438Wq i).toQ : ℝ) := by
  intro i
  have h : (L2438Cq i).toQ - (L2438Lo i).toQ ≤ (L2438Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2438Hwhi : ∀ i, ((L2438Hi i).toQ : ℝ) - ((L2438Cq i).toQ : ℝ) ≤ ((L2438Wq i).toQ : ℝ) := by
  intro i
  have h : (L2438Hi i).toQ - (L2438Cq i).toQ ≤ (L2438Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2438Ctx : NLCtx L2438Cert :=
  mkCtx L2438Cert L2438Hlo L2438Hhi L2438Hwlo L2438Hwhi

/-- **The packed terminal accepts `L2438`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2438Term : pCheckTerm L2438W L2438Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2438TermPos : ∀ x ∈ L2438Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2438Ctx) L2438W_le L2438W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2438Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2438Shape pshapes_len)
    L2438Shape hpos hfoldPS L2438Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2438Bank {x : Fin 6 → ℝ} (hx : x ∈ L2438Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2438TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2439 -/

def L2439Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2439Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2439Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2439Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2439Cert : NLICert6 := mkRad2Cert L2439Lo L2439Hi L2439Cq L2439Wq

def L2439W : Fin 6 → PInt := rad2W L2439Cert

theorem L2439W_le : ∀ i, (L2439Cert.wq i).toQ ≤ (L2439W i).toQ := rad2W_le _

theorem L2439W_nonneg : ∀ i, 0 ≤ (L2439Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2439Wq i).toQ := by fin_cases i <;> norm_num [L2439Wq, QR.toQ]
  exact h

theorem L2439Shape : L2439Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2439Hlo : ∀ i, ((L2439Lo i).toQ : ℝ) ≤ ((L2439Cq i).toQ : ℝ) := by
  intro i
  have h : (L2439Lo i).toQ ≤ (L2439Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2439Hhi : ∀ i, ((L2439Cq i).toQ : ℝ) ≤ ((L2439Hi i).toQ : ℝ) := by
  intro i
  have h : (L2439Cq i).toQ ≤ (L2439Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2439Hwlo : ∀ i, ((L2439Cq i).toQ : ℝ) - ((L2439Lo i).toQ : ℝ) ≤ ((L2439Wq i).toQ : ℝ) := by
  intro i
  have h : (L2439Cq i).toQ - (L2439Lo i).toQ ≤ (L2439Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2439Hwhi : ∀ i, ((L2439Hi i).toQ : ℝ) - ((L2439Cq i).toQ : ℝ) ≤ ((L2439Wq i).toQ : ℝ) := by
  intro i
  have h : (L2439Hi i).toQ - (L2439Cq i).toQ ≤ (L2439Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2439Ctx : NLCtx L2439Cert :=
  mkCtx L2439Cert L2439Hlo L2439Hhi L2439Hwlo L2439Hwhi

/-- **The packed terminal accepts `L2439`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2439Term : pCheckTerm L2439W L2439Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2439TermPos : ∀ x ∈ L2439Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2439Ctx) L2439W_le L2439W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2439Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2439Shape pshapes_len)
    L2439Shape hpos hfoldPS L2439Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2439Bank {x : Fin 6 → ℝ} (hx : x ∈ L2439Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2439TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2440 -/

def L2440Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2440Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2440Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2440Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2440Cert : NLICert6 := mkRad2Cert L2440Lo L2440Hi L2440Cq L2440Wq

def L2440W : Fin 6 → PInt := rad2W L2440Cert

theorem L2440W_le : ∀ i, (L2440Cert.wq i).toQ ≤ (L2440W i).toQ := rad2W_le _

theorem L2440W_nonneg : ∀ i, 0 ≤ (L2440Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2440Wq i).toQ := by fin_cases i <;> norm_num [L2440Wq, QR.toQ]
  exact h

theorem L2440Shape : L2440Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2440Hlo : ∀ i, ((L2440Lo i).toQ : ℝ) ≤ ((L2440Cq i).toQ : ℝ) := by
  intro i
  have h : (L2440Lo i).toQ ≤ (L2440Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2440Hhi : ∀ i, ((L2440Cq i).toQ : ℝ) ≤ ((L2440Hi i).toQ : ℝ) := by
  intro i
  have h : (L2440Cq i).toQ ≤ (L2440Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2440Hwlo : ∀ i, ((L2440Cq i).toQ : ℝ) - ((L2440Lo i).toQ : ℝ) ≤ ((L2440Wq i).toQ : ℝ) := by
  intro i
  have h : (L2440Cq i).toQ - (L2440Lo i).toQ ≤ (L2440Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2440Hwhi : ∀ i, ((L2440Hi i).toQ : ℝ) - ((L2440Cq i).toQ : ℝ) ≤ ((L2440Wq i).toQ : ℝ) := by
  intro i
  have h : (L2440Hi i).toQ - (L2440Cq i).toQ ≤ (L2440Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2440Ctx : NLCtx L2440Cert :=
  mkCtx L2440Cert L2440Hlo L2440Hhi L2440Hwlo L2440Hwhi

/-- **The packed terminal accepts `L2440`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2440Term : pCheckTerm L2440W L2440Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2440TermPos : ∀ x ∈ L2440Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2440Ctx) L2440W_le L2440W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2440Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2440Shape pshapes_len)
    L2440Shape hpos hfoldPS L2440Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2440Bank {x : Fin 6 → ℝ} (hx : x ∈ L2440Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2440TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2441 -/

def L2441Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2441Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2441Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2441Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2441Cert : NLICert6 := mkRad2Cert L2441Lo L2441Hi L2441Cq L2441Wq

def L2441W : Fin 6 → PInt := rad2W L2441Cert

theorem L2441W_le : ∀ i, (L2441Cert.wq i).toQ ≤ (L2441W i).toQ := rad2W_le _

theorem L2441W_nonneg : ∀ i, 0 ≤ (L2441Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2441Wq i).toQ := by fin_cases i <;> norm_num [L2441Wq, QR.toQ]
  exact h

theorem L2441Shape : L2441Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2441Hlo : ∀ i, ((L2441Lo i).toQ : ℝ) ≤ ((L2441Cq i).toQ : ℝ) := by
  intro i
  have h : (L2441Lo i).toQ ≤ (L2441Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2441Hhi : ∀ i, ((L2441Cq i).toQ : ℝ) ≤ ((L2441Hi i).toQ : ℝ) := by
  intro i
  have h : (L2441Cq i).toQ ≤ (L2441Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2441Hwlo : ∀ i, ((L2441Cq i).toQ : ℝ) - ((L2441Lo i).toQ : ℝ) ≤ ((L2441Wq i).toQ : ℝ) := by
  intro i
  have h : (L2441Cq i).toQ - (L2441Lo i).toQ ≤ (L2441Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2441Hwhi : ∀ i, ((L2441Hi i).toQ : ℝ) - ((L2441Cq i).toQ : ℝ) ≤ ((L2441Wq i).toQ : ℝ) := by
  intro i
  have h : (L2441Hi i).toQ - (L2441Cq i).toQ ≤ (L2441Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2441Ctx : NLCtx L2441Cert :=
  mkCtx L2441Cert L2441Hlo L2441Hhi L2441Hwlo L2441Hwhi

/-- **The packed terminal accepts `L2441`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2441Term : pCheckTerm L2441W L2441Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2441TermPos : ∀ x ∈ L2441Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2441Ctx) L2441W_le L2441W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2441Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2441Shape pshapes_len)
    L2441Shape hpos hfoldPS L2441Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2441Bank {x : Fin 6 → ℝ} (hx : x ∈ L2441Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2441TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2442 -/

def L2442Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2442Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2442Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2442Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2442Cert : NLICert6 := mkRad2Cert L2442Lo L2442Hi L2442Cq L2442Wq

def L2442W : Fin 6 → PInt := rad2W L2442Cert

theorem L2442W_le : ∀ i, (L2442Cert.wq i).toQ ≤ (L2442W i).toQ := rad2W_le _

theorem L2442W_nonneg : ∀ i, 0 ≤ (L2442Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2442Wq i).toQ := by fin_cases i <;> norm_num [L2442Wq, QR.toQ]
  exact h

theorem L2442Shape : L2442Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2442Hlo : ∀ i, ((L2442Lo i).toQ : ℝ) ≤ ((L2442Cq i).toQ : ℝ) := by
  intro i
  have h : (L2442Lo i).toQ ≤ (L2442Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2442Hhi : ∀ i, ((L2442Cq i).toQ : ℝ) ≤ ((L2442Hi i).toQ : ℝ) := by
  intro i
  have h : (L2442Cq i).toQ ≤ (L2442Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2442Hwlo : ∀ i, ((L2442Cq i).toQ : ℝ) - ((L2442Lo i).toQ : ℝ) ≤ ((L2442Wq i).toQ : ℝ) := by
  intro i
  have h : (L2442Cq i).toQ - (L2442Lo i).toQ ≤ (L2442Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2442Hwhi : ∀ i, ((L2442Hi i).toQ : ℝ) - ((L2442Cq i).toQ : ℝ) ≤ ((L2442Wq i).toQ : ℝ) := by
  intro i
  have h : (L2442Hi i).toQ - (L2442Cq i).toQ ≤ (L2442Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2442Ctx : NLCtx L2442Cert :=
  mkCtx L2442Cert L2442Hlo L2442Hhi L2442Hwlo L2442Hwhi

/-- **The packed terminal accepts `L2442`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2442Term : pCheckTerm L2442W L2442Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2442TermPos : ∀ x ∈ L2442Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2442Ctx) L2442W_le L2442W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2442Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2442Shape pshapes_len)
    L2442Shape hpos hfoldPS L2442Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2442Bank {x : Fin 6 → ℝ} (hx : x ∈ L2442Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2442TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2443 -/

def L2443Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2443Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2443Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2443Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2443Cert : NLICert6 := mkRad2Cert L2443Lo L2443Hi L2443Cq L2443Wq

def L2443W : Fin 6 → PInt := rad2W L2443Cert

theorem L2443W_le : ∀ i, (L2443Cert.wq i).toQ ≤ (L2443W i).toQ := rad2W_le _

theorem L2443W_nonneg : ∀ i, 0 ≤ (L2443Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2443Wq i).toQ := by fin_cases i <;> norm_num [L2443Wq, QR.toQ]
  exact h

theorem L2443Shape : L2443Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2443Hlo : ∀ i, ((L2443Lo i).toQ : ℝ) ≤ ((L2443Cq i).toQ : ℝ) := by
  intro i
  have h : (L2443Lo i).toQ ≤ (L2443Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2443Hhi : ∀ i, ((L2443Cq i).toQ : ℝ) ≤ ((L2443Hi i).toQ : ℝ) := by
  intro i
  have h : (L2443Cq i).toQ ≤ (L2443Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2443Hwlo : ∀ i, ((L2443Cq i).toQ : ℝ) - ((L2443Lo i).toQ : ℝ) ≤ ((L2443Wq i).toQ : ℝ) := by
  intro i
  have h : (L2443Cq i).toQ - (L2443Lo i).toQ ≤ (L2443Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2443Hwhi : ∀ i, ((L2443Hi i).toQ : ℝ) - ((L2443Cq i).toQ : ℝ) ≤ ((L2443Wq i).toQ : ℝ) := by
  intro i
  have h : (L2443Hi i).toQ - (L2443Cq i).toQ ≤ (L2443Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2443Ctx : NLCtx L2443Cert :=
  mkCtx L2443Cert L2443Hlo L2443Hhi L2443Hwlo L2443Hwhi

/-- **The packed terminal accepts `L2443`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2443Term : pCheckTerm L2443W L2443Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2443TermPos : ∀ x ∈ L2443Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2443Ctx) L2443W_le L2443W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2443Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2443Shape pshapes_len)
    L2443Shape hpos hfoldPS L2443Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2443Bank {x : Fin 6 → ℝ} (hx : x ∈ L2443Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2443TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2444 -/

def L2444Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2444Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2444Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2444Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2444Cert : NLICert6 := mkRad2Cert L2444Lo L2444Hi L2444Cq L2444Wq

def L2444W : Fin 6 → PInt := rad2W L2444Cert

theorem L2444W_le : ∀ i, (L2444Cert.wq i).toQ ≤ (L2444W i).toQ := rad2W_le _

theorem L2444W_nonneg : ∀ i, 0 ≤ (L2444Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2444Wq i).toQ := by fin_cases i <;> norm_num [L2444Wq, QR.toQ]
  exact h

theorem L2444Shape : L2444Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2444Hlo : ∀ i, ((L2444Lo i).toQ : ℝ) ≤ ((L2444Cq i).toQ : ℝ) := by
  intro i
  have h : (L2444Lo i).toQ ≤ (L2444Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2444Hhi : ∀ i, ((L2444Cq i).toQ : ℝ) ≤ ((L2444Hi i).toQ : ℝ) := by
  intro i
  have h : (L2444Cq i).toQ ≤ (L2444Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2444Hwlo : ∀ i, ((L2444Cq i).toQ : ℝ) - ((L2444Lo i).toQ : ℝ) ≤ ((L2444Wq i).toQ : ℝ) := by
  intro i
  have h : (L2444Cq i).toQ - (L2444Lo i).toQ ≤ (L2444Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2444Hwhi : ∀ i, ((L2444Hi i).toQ : ℝ) - ((L2444Cq i).toQ : ℝ) ≤ ((L2444Wq i).toQ : ℝ) := by
  intro i
  have h : (L2444Hi i).toQ - (L2444Cq i).toQ ≤ (L2444Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2444Ctx : NLCtx L2444Cert :=
  mkCtx L2444Cert L2444Hlo L2444Hhi L2444Hwlo L2444Hwhi

/-- **The packed terminal accepts `L2444`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2444Term : pCheckTerm L2444W L2444Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2444TermPos : ∀ x ∈ L2444Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2444Ctx) L2444W_le L2444W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2444Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2444Shape pshapes_len)
    L2444Shape hpos hfoldPS L2444Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2444Bank {x : Fin 6 → ℝ} (hx : x ∈ L2444Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2444TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2445 -/

def L2445Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2445Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2445Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2445Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2445Cert : NLICert6 := mkRad2Cert L2445Lo L2445Hi L2445Cq L2445Wq

def L2445W : Fin 6 → PInt := rad2W L2445Cert

theorem L2445W_le : ∀ i, (L2445Cert.wq i).toQ ≤ (L2445W i).toQ := rad2W_le _

theorem L2445W_nonneg : ∀ i, 0 ≤ (L2445Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2445Wq i).toQ := by fin_cases i <;> norm_num [L2445Wq, QR.toQ]
  exact h

theorem L2445Shape : L2445Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2445Hlo : ∀ i, ((L2445Lo i).toQ : ℝ) ≤ ((L2445Cq i).toQ : ℝ) := by
  intro i
  have h : (L2445Lo i).toQ ≤ (L2445Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2445Hhi : ∀ i, ((L2445Cq i).toQ : ℝ) ≤ ((L2445Hi i).toQ : ℝ) := by
  intro i
  have h : (L2445Cq i).toQ ≤ (L2445Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2445Hwlo : ∀ i, ((L2445Cq i).toQ : ℝ) - ((L2445Lo i).toQ : ℝ) ≤ ((L2445Wq i).toQ : ℝ) := by
  intro i
  have h : (L2445Cq i).toQ - (L2445Lo i).toQ ≤ (L2445Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2445Hwhi : ∀ i, ((L2445Hi i).toQ : ℝ) - ((L2445Cq i).toQ : ℝ) ≤ ((L2445Wq i).toQ : ℝ) := by
  intro i
  have h : (L2445Hi i).toQ - (L2445Cq i).toQ ≤ (L2445Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2445Ctx : NLCtx L2445Cert :=
  mkCtx L2445Cert L2445Hlo L2445Hhi L2445Hwlo L2445Hwhi

/-- **The packed terminal accepts `L2445`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2445Term : pCheckTerm L2445W L2445Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2445TermPos : ∀ x ∈ L2445Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2445Ctx) L2445W_le L2445W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2445Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2445Shape pshapes_len)
    L2445Shape hpos hfoldPS L2445Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2445Bank {x : Fin 6 → ℝ} (hx : x ∈ L2445Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2445TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2446 -/

def L2446Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2446Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2446Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2446Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2446Cert : NLICert6 := mkRad2Cert L2446Lo L2446Hi L2446Cq L2446Wq

def L2446W : Fin 6 → PInt := rad2W L2446Cert

theorem L2446W_le : ∀ i, (L2446Cert.wq i).toQ ≤ (L2446W i).toQ := rad2W_le _

theorem L2446W_nonneg : ∀ i, 0 ≤ (L2446Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2446Wq i).toQ := by fin_cases i <;> norm_num [L2446Wq, QR.toQ]
  exact h

theorem L2446Shape : L2446Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2446Hlo : ∀ i, ((L2446Lo i).toQ : ℝ) ≤ ((L2446Cq i).toQ : ℝ) := by
  intro i
  have h : (L2446Lo i).toQ ≤ (L2446Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2446Hhi : ∀ i, ((L2446Cq i).toQ : ℝ) ≤ ((L2446Hi i).toQ : ℝ) := by
  intro i
  have h : (L2446Cq i).toQ ≤ (L2446Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2446Hwlo : ∀ i, ((L2446Cq i).toQ : ℝ) - ((L2446Lo i).toQ : ℝ) ≤ ((L2446Wq i).toQ : ℝ) := by
  intro i
  have h : (L2446Cq i).toQ - (L2446Lo i).toQ ≤ (L2446Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2446Hwhi : ∀ i, ((L2446Hi i).toQ : ℝ) - ((L2446Cq i).toQ : ℝ) ≤ ((L2446Wq i).toQ : ℝ) := by
  intro i
  have h : (L2446Hi i).toQ - (L2446Cq i).toQ ≤ (L2446Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2446Ctx : NLCtx L2446Cert :=
  mkCtx L2446Cert L2446Hlo L2446Hhi L2446Hwlo L2446Hwhi

/-- **The packed terminal accepts `L2446`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2446Term : pCheckTerm L2446W L2446Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2446TermPos : ∀ x ∈ L2446Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2446Ctx) L2446W_le L2446W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2446Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2446Shape pshapes_len)
    L2446Shape hpos hfoldPS L2446Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2446Bank {x : Fin 6 → ℝ} (hx : x ∈ L2446Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2446TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2447 -/

def L2447Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2447Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2447Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2447Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2447Cert : NLICert6 := mkRad2Cert L2447Lo L2447Hi L2447Cq L2447Wq

def L2447W : Fin 6 → PInt := rad2W L2447Cert

theorem L2447W_le : ∀ i, (L2447Cert.wq i).toQ ≤ (L2447W i).toQ := rad2W_le _

theorem L2447W_nonneg : ∀ i, 0 ≤ (L2447Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2447Wq i).toQ := by fin_cases i <;> norm_num [L2447Wq, QR.toQ]
  exact h

theorem L2447Shape : L2447Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2447Hlo : ∀ i, ((L2447Lo i).toQ : ℝ) ≤ ((L2447Cq i).toQ : ℝ) := by
  intro i
  have h : (L2447Lo i).toQ ≤ (L2447Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2447Hhi : ∀ i, ((L2447Cq i).toQ : ℝ) ≤ ((L2447Hi i).toQ : ℝ) := by
  intro i
  have h : (L2447Cq i).toQ ≤ (L2447Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2447Hwlo : ∀ i, ((L2447Cq i).toQ : ℝ) - ((L2447Lo i).toQ : ℝ) ≤ ((L2447Wq i).toQ : ℝ) := by
  intro i
  have h : (L2447Cq i).toQ - (L2447Lo i).toQ ≤ (L2447Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2447Hwhi : ∀ i, ((L2447Hi i).toQ : ℝ) - ((L2447Cq i).toQ : ℝ) ≤ ((L2447Wq i).toQ : ℝ) := by
  intro i
  have h : (L2447Hi i).toQ - (L2447Cq i).toQ ≤ (L2447Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2447Ctx : NLCtx L2447Cert :=
  mkCtx L2447Cert L2447Hlo L2447Hhi L2447Hwlo L2447Hwhi

/-- **The packed terminal accepts `L2447`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2447Term : pCheckTerm L2447W L2447Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2447TermPos : ∀ x ∈ L2447Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2447Ctx) L2447W_le L2447W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2447Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2447Shape pshapes_len)
    L2447Shape hpos hfoldPS L2447Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2447Bank {x : Fin 6 → ℝ} (hx : x ∈ L2447Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2447TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
