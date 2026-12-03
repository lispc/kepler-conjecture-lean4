/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_027 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0432 -/

def L0432Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0432Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0432Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0432Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0432Cert : NLICert6 := mkRad2Cert L0432Lo L0432Hi L0432Cq L0432Wq

def L0432W : Fin 6 → PInt := rad2W L0432Cert

theorem L0432W_le : ∀ i, (L0432Cert.wq i).toQ ≤ (L0432W i).toQ := rad2W_le _

theorem L0432W_nonneg : ∀ i, 0 ≤ (L0432Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0432Wq i).toQ := by fin_cases i <;> norm_num [L0432Wq, QR.toQ]
  exact h

theorem L0432Shape : L0432Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0432Hlo : ∀ i, ((L0432Lo i).toQ : ℝ) ≤ ((L0432Cq i).toQ : ℝ) := by
  intro i
  have h : (L0432Lo i).toQ ≤ (L0432Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0432Hhi : ∀ i, ((L0432Cq i).toQ : ℝ) ≤ ((L0432Hi i).toQ : ℝ) := by
  intro i
  have h : (L0432Cq i).toQ ≤ (L0432Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0432Hwlo : ∀ i, ((L0432Cq i).toQ : ℝ) - ((L0432Lo i).toQ : ℝ) ≤ ((L0432Wq i).toQ : ℝ) := by
  intro i
  have h : (L0432Cq i).toQ - (L0432Lo i).toQ ≤ (L0432Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0432Hwhi : ∀ i, ((L0432Hi i).toQ : ℝ) - ((L0432Cq i).toQ : ℝ) ≤ ((L0432Wq i).toQ : ℝ) := by
  intro i
  have h : (L0432Hi i).toQ - (L0432Cq i).toQ ≤ (L0432Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0432Ctx : NLCtx L0432Cert :=
  mkCtx L0432Cert L0432Hlo L0432Hhi L0432Hwlo L0432Hwhi

/-- **The packed terminal accepts `L0432`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0432Term : pCheckTerm L0432W L0432Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0432TermPos : ∀ x ∈ L0432Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0432Ctx) L0432W_le L0432W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0432Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0432Shape pshapes_len)
    L0432Shape hpos hfoldPS L0432Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0432Bank {x : Fin 6 → ℝ} (hx : x ∈ L0432Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0432TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0433 -/

def L0433Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0433Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0433Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0433Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0433Cert : NLICert6 := mkRad2Cert L0433Lo L0433Hi L0433Cq L0433Wq

def L0433W : Fin 6 → PInt := rad2W L0433Cert

theorem L0433W_le : ∀ i, (L0433Cert.wq i).toQ ≤ (L0433W i).toQ := rad2W_le _

theorem L0433W_nonneg : ∀ i, 0 ≤ (L0433Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0433Wq i).toQ := by fin_cases i <;> norm_num [L0433Wq, QR.toQ]
  exact h

theorem L0433Shape : L0433Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0433Hlo : ∀ i, ((L0433Lo i).toQ : ℝ) ≤ ((L0433Cq i).toQ : ℝ) := by
  intro i
  have h : (L0433Lo i).toQ ≤ (L0433Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0433Hhi : ∀ i, ((L0433Cq i).toQ : ℝ) ≤ ((L0433Hi i).toQ : ℝ) := by
  intro i
  have h : (L0433Cq i).toQ ≤ (L0433Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0433Hwlo : ∀ i, ((L0433Cq i).toQ : ℝ) - ((L0433Lo i).toQ : ℝ) ≤ ((L0433Wq i).toQ : ℝ) := by
  intro i
  have h : (L0433Cq i).toQ - (L0433Lo i).toQ ≤ (L0433Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0433Hwhi : ∀ i, ((L0433Hi i).toQ : ℝ) - ((L0433Cq i).toQ : ℝ) ≤ ((L0433Wq i).toQ : ℝ) := by
  intro i
  have h : (L0433Hi i).toQ - (L0433Cq i).toQ ≤ (L0433Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0433Ctx : NLCtx L0433Cert :=
  mkCtx L0433Cert L0433Hlo L0433Hhi L0433Hwlo L0433Hwhi

/-- **The packed terminal accepts `L0433`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0433Term : pCheckTerm L0433W L0433Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0433TermPos : ∀ x ∈ L0433Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0433Ctx) L0433W_le L0433W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0433Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0433Shape pshapes_len)
    L0433Shape hpos hfoldPS L0433Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0433Bank {x : Fin 6 → ℝ} (hx : x ∈ L0433Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0433TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0434 -/

def L0434Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0434Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0434Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0434Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0434Cert : NLICert6 := mkRad2Cert L0434Lo L0434Hi L0434Cq L0434Wq

def L0434W : Fin 6 → PInt := rad2W L0434Cert

theorem L0434W_le : ∀ i, (L0434Cert.wq i).toQ ≤ (L0434W i).toQ := rad2W_le _

theorem L0434W_nonneg : ∀ i, 0 ≤ (L0434Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0434Wq i).toQ := by fin_cases i <;> norm_num [L0434Wq, QR.toQ]
  exact h

theorem L0434Shape : L0434Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0434Hlo : ∀ i, ((L0434Lo i).toQ : ℝ) ≤ ((L0434Cq i).toQ : ℝ) := by
  intro i
  have h : (L0434Lo i).toQ ≤ (L0434Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0434Hhi : ∀ i, ((L0434Cq i).toQ : ℝ) ≤ ((L0434Hi i).toQ : ℝ) := by
  intro i
  have h : (L0434Cq i).toQ ≤ (L0434Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0434Hwlo : ∀ i, ((L0434Cq i).toQ : ℝ) - ((L0434Lo i).toQ : ℝ) ≤ ((L0434Wq i).toQ : ℝ) := by
  intro i
  have h : (L0434Cq i).toQ - (L0434Lo i).toQ ≤ (L0434Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0434Hwhi : ∀ i, ((L0434Hi i).toQ : ℝ) - ((L0434Cq i).toQ : ℝ) ≤ ((L0434Wq i).toQ : ℝ) := by
  intro i
  have h : (L0434Hi i).toQ - (L0434Cq i).toQ ≤ (L0434Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0434Ctx : NLCtx L0434Cert :=
  mkCtx L0434Cert L0434Hlo L0434Hhi L0434Hwlo L0434Hwhi

/-- **The packed terminal accepts `L0434`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0434Term : pCheckTerm L0434W L0434Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0434TermPos : ∀ x ∈ L0434Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0434Ctx) L0434W_le L0434W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0434Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0434Shape pshapes_len)
    L0434Shape hpos hfoldPS L0434Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0434Bank {x : Fin 6 → ℝ} (hx : x ∈ L0434Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0434TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0435 -/

def L0435Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0435Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0435Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0435Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0435Cert : NLICert6 := mkRad2Cert L0435Lo L0435Hi L0435Cq L0435Wq

def L0435W : Fin 6 → PInt := rad2W L0435Cert

theorem L0435W_le : ∀ i, (L0435Cert.wq i).toQ ≤ (L0435W i).toQ := rad2W_le _

theorem L0435W_nonneg : ∀ i, 0 ≤ (L0435Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0435Wq i).toQ := by fin_cases i <;> norm_num [L0435Wq, QR.toQ]
  exact h

theorem L0435Shape : L0435Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0435Hlo : ∀ i, ((L0435Lo i).toQ : ℝ) ≤ ((L0435Cq i).toQ : ℝ) := by
  intro i
  have h : (L0435Lo i).toQ ≤ (L0435Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0435Hhi : ∀ i, ((L0435Cq i).toQ : ℝ) ≤ ((L0435Hi i).toQ : ℝ) := by
  intro i
  have h : (L0435Cq i).toQ ≤ (L0435Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0435Hwlo : ∀ i, ((L0435Cq i).toQ : ℝ) - ((L0435Lo i).toQ : ℝ) ≤ ((L0435Wq i).toQ : ℝ) := by
  intro i
  have h : (L0435Cq i).toQ - (L0435Lo i).toQ ≤ (L0435Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0435Hwhi : ∀ i, ((L0435Hi i).toQ : ℝ) - ((L0435Cq i).toQ : ℝ) ≤ ((L0435Wq i).toQ : ℝ) := by
  intro i
  have h : (L0435Hi i).toQ - (L0435Cq i).toQ ≤ (L0435Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0435Ctx : NLCtx L0435Cert :=
  mkCtx L0435Cert L0435Hlo L0435Hhi L0435Hwlo L0435Hwhi

/-- **The packed terminal accepts `L0435`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0435Term : pCheckTerm L0435W L0435Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0435TermPos : ∀ x ∈ L0435Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0435Ctx) L0435W_le L0435W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0435Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0435Shape pshapes_len)
    L0435Shape hpos hfoldPS L0435Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0435Bank {x : Fin 6 → ℝ} (hx : x ∈ L0435Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0435TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0436 -/

def L0436Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0436Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0436Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0436Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0436Cert : NLICert6 := mkRad2Cert L0436Lo L0436Hi L0436Cq L0436Wq

def L0436W : Fin 6 → PInt := rad2W L0436Cert

theorem L0436W_le : ∀ i, (L0436Cert.wq i).toQ ≤ (L0436W i).toQ := rad2W_le _

theorem L0436W_nonneg : ∀ i, 0 ≤ (L0436Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0436Wq i).toQ := by fin_cases i <;> norm_num [L0436Wq, QR.toQ]
  exact h

theorem L0436Shape : L0436Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0436Hlo : ∀ i, ((L0436Lo i).toQ : ℝ) ≤ ((L0436Cq i).toQ : ℝ) := by
  intro i
  have h : (L0436Lo i).toQ ≤ (L0436Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0436Hhi : ∀ i, ((L0436Cq i).toQ : ℝ) ≤ ((L0436Hi i).toQ : ℝ) := by
  intro i
  have h : (L0436Cq i).toQ ≤ (L0436Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0436Hwlo : ∀ i, ((L0436Cq i).toQ : ℝ) - ((L0436Lo i).toQ : ℝ) ≤ ((L0436Wq i).toQ : ℝ) := by
  intro i
  have h : (L0436Cq i).toQ - (L0436Lo i).toQ ≤ (L0436Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0436Hwhi : ∀ i, ((L0436Hi i).toQ : ℝ) - ((L0436Cq i).toQ : ℝ) ≤ ((L0436Wq i).toQ : ℝ) := by
  intro i
  have h : (L0436Hi i).toQ - (L0436Cq i).toQ ≤ (L0436Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0436Ctx : NLCtx L0436Cert :=
  mkCtx L0436Cert L0436Hlo L0436Hhi L0436Hwlo L0436Hwhi

/-- **The packed terminal accepts `L0436`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0436Term : pCheckTerm L0436W L0436Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0436TermPos : ∀ x ∈ L0436Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0436Ctx) L0436W_le L0436W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0436Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0436Shape pshapes_len)
    L0436Shape hpos hfoldPS L0436Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0436Bank {x : Fin 6 → ℝ} (hx : x ∈ L0436Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0436TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0437 -/

def L0437Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0437Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0437Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0437Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0437Cert : NLICert6 := mkRad2Cert L0437Lo L0437Hi L0437Cq L0437Wq

def L0437W : Fin 6 → PInt := rad2W L0437Cert

theorem L0437W_le : ∀ i, (L0437Cert.wq i).toQ ≤ (L0437W i).toQ := rad2W_le _

theorem L0437W_nonneg : ∀ i, 0 ≤ (L0437Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0437Wq i).toQ := by fin_cases i <;> norm_num [L0437Wq, QR.toQ]
  exact h

theorem L0437Shape : L0437Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0437Hlo : ∀ i, ((L0437Lo i).toQ : ℝ) ≤ ((L0437Cq i).toQ : ℝ) := by
  intro i
  have h : (L0437Lo i).toQ ≤ (L0437Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0437Hhi : ∀ i, ((L0437Cq i).toQ : ℝ) ≤ ((L0437Hi i).toQ : ℝ) := by
  intro i
  have h : (L0437Cq i).toQ ≤ (L0437Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0437Hwlo : ∀ i, ((L0437Cq i).toQ : ℝ) - ((L0437Lo i).toQ : ℝ) ≤ ((L0437Wq i).toQ : ℝ) := by
  intro i
  have h : (L0437Cq i).toQ - (L0437Lo i).toQ ≤ (L0437Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0437Hwhi : ∀ i, ((L0437Hi i).toQ : ℝ) - ((L0437Cq i).toQ : ℝ) ≤ ((L0437Wq i).toQ : ℝ) := by
  intro i
  have h : (L0437Hi i).toQ - (L0437Cq i).toQ ≤ (L0437Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0437Ctx : NLCtx L0437Cert :=
  mkCtx L0437Cert L0437Hlo L0437Hhi L0437Hwlo L0437Hwhi

/-- **The packed terminal accepts `L0437`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0437Term : pCheckTerm L0437W L0437Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0437TermPos : ∀ x ∈ L0437Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0437Ctx) L0437W_le L0437W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0437Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0437Shape pshapes_len)
    L0437Shape hpos hfoldPS L0437Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0437Bank {x : Fin 6 → ℝ} (hx : x ∈ L0437Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0437TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0438 -/

def L0438Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0438Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0438Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0438Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0438Cert : NLICert6 := mkRad2Cert L0438Lo L0438Hi L0438Cq L0438Wq

def L0438W : Fin 6 → PInt := rad2W L0438Cert

theorem L0438W_le : ∀ i, (L0438Cert.wq i).toQ ≤ (L0438W i).toQ := rad2W_le _

theorem L0438W_nonneg : ∀ i, 0 ≤ (L0438Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0438Wq i).toQ := by fin_cases i <;> norm_num [L0438Wq, QR.toQ]
  exact h

theorem L0438Shape : L0438Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0438Hlo : ∀ i, ((L0438Lo i).toQ : ℝ) ≤ ((L0438Cq i).toQ : ℝ) := by
  intro i
  have h : (L0438Lo i).toQ ≤ (L0438Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0438Hhi : ∀ i, ((L0438Cq i).toQ : ℝ) ≤ ((L0438Hi i).toQ : ℝ) := by
  intro i
  have h : (L0438Cq i).toQ ≤ (L0438Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0438Hwlo : ∀ i, ((L0438Cq i).toQ : ℝ) - ((L0438Lo i).toQ : ℝ) ≤ ((L0438Wq i).toQ : ℝ) := by
  intro i
  have h : (L0438Cq i).toQ - (L0438Lo i).toQ ≤ (L0438Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0438Hwhi : ∀ i, ((L0438Hi i).toQ : ℝ) - ((L0438Cq i).toQ : ℝ) ≤ ((L0438Wq i).toQ : ℝ) := by
  intro i
  have h : (L0438Hi i).toQ - (L0438Cq i).toQ ≤ (L0438Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0438Ctx : NLCtx L0438Cert :=
  mkCtx L0438Cert L0438Hlo L0438Hhi L0438Hwlo L0438Hwhi

/-- **The packed terminal accepts `L0438`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0438Term : pCheckTerm L0438W L0438Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0438TermPos : ∀ x ∈ L0438Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0438Ctx) L0438W_le L0438W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0438Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0438Shape pshapes_len)
    L0438Shape hpos hfoldPS L0438Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0438Bank {x : Fin 6 → ℝ} (hx : x ∈ L0438Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0438TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0439 -/

def L0439Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0439Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0439Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0439Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0439Cert : NLICert6 := mkRad2Cert L0439Lo L0439Hi L0439Cq L0439Wq

def L0439W : Fin 6 → PInt := rad2W L0439Cert

theorem L0439W_le : ∀ i, (L0439Cert.wq i).toQ ≤ (L0439W i).toQ := rad2W_le _

theorem L0439W_nonneg : ∀ i, 0 ≤ (L0439Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0439Wq i).toQ := by fin_cases i <;> norm_num [L0439Wq, QR.toQ]
  exact h

theorem L0439Shape : L0439Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0439Hlo : ∀ i, ((L0439Lo i).toQ : ℝ) ≤ ((L0439Cq i).toQ : ℝ) := by
  intro i
  have h : (L0439Lo i).toQ ≤ (L0439Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0439Hhi : ∀ i, ((L0439Cq i).toQ : ℝ) ≤ ((L0439Hi i).toQ : ℝ) := by
  intro i
  have h : (L0439Cq i).toQ ≤ (L0439Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0439Hwlo : ∀ i, ((L0439Cq i).toQ : ℝ) - ((L0439Lo i).toQ : ℝ) ≤ ((L0439Wq i).toQ : ℝ) := by
  intro i
  have h : (L0439Cq i).toQ - (L0439Lo i).toQ ≤ (L0439Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0439Hwhi : ∀ i, ((L0439Hi i).toQ : ℝ) - ((L0439Cq i).toQ : ℝ) ≤ ((L0439Wq i).toQ : ℝ) := by
  intro i
  have h : (L0439Hi i).toQ - (L0439Cq i).toQ ≤ (L0439Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0439Ctx : NLCtx L0439Cert :=
  mkCtx L0439Cert L0439Hlo L0439Hhi L0439Hwlo L0439Hwhi

/-- **The packed terminal accepts `L0439`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0439Term : pCheckTerm L0439W L0439Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0439TermPos : ∀ x ∈ L0439Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0439Ctx) L0439W_le L0439W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0439Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0439Shape pshapes_len)
    L0439Shape hpos hfoldPS L0439Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0439Bank {x : Fin 6 → ℝ} (hx : x ∈ L0439Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0439TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0440 -/

def L0440Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0440Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0440Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0440Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0440Cert : NLICert6 := mkRad2Cert L0440Lo L0440Hi L0440Cq L0440Wq

def L0440W : Fin 6 → PInt := rad2W L0440Cert

theorem L0440W_le : ∀ i, (L0440Cert.wq i).toQ ≤ (L0440W i).toQ := rad2W_le _

theorem L0440W_nonneg : ∀ i, 0 ≤ (L0440Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0440Wq i).toQ := by fin_cases i <;> norm_num [L0440Wq, QR.toQ]
  exact h

theorem L0440Shape : L0440Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0440Hlo : ∀ i, ((L0440Lo i).toQ : ℝ) ≤ ((L0440Cq i).toQ : ℝ) := by
  intro i
  have h : (L0440Lo i).toQ ≤ (L0440Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0440Hhi : ∀ i, ((L0440Cq i).toQ : ℝ) ≤ ((L0440Hi i).toQ : ℝ) := by
  intro i
  have h : (L0440Cq i).toQ ≤ (L0440Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0440Hwlo : ∀ i, ((L0440Cq i).toQ : ℝ) - ((L0440Lo i).toQ : ℝ) ≤ ((L0440Wq i).toQ : ℝ) := by
  intro i
  have h : (L0440Cq i).toQ - (L0440Lo i).toQ ≤ (L0440Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0440Hwhi : ∀ i, ((L0440Hi i).toQ : ℝ) - ((L0440Cq i).toQ : ℝ) ≤ ((L0440Wq i).toQ : ℝ) := by
  intro i
  have h : (L0440Hi i).toQ - (L0440Cq i).toQ ≤ (L0440Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0440Ctx : NLCtx L0440Cert :=
  mkCtx L0440Cert L0440Hlo L0440Hhi L0440Hwlo L0440Hwhi

/-- **The packed terminal accepts `L0440`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0440Term : pCheckTerm L0440W L0440Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0440TermPos : ∀ x ∈ L0440Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0440Ctx) L0440W_le L0440W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0440Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0440Shape pshapes_len)
    L0440Shape hpos hfoldPS L0440Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0440Bank {x : Fin 6 → ℝ} (hx : x ∈ L0440Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0440TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0441 -/

def L0441Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0441Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0441Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0441Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0441Cert : NLICert6 := mkRad2Cert L0441Lo L0441Hi L0441Cq L0441Wq

def L0441W : Fin 6 → PInt := rad2W L0441Cert

theorem L0441W_le : ∀ i, (L0441Cert.wq i).toQ ≤ (L0441W i).toQ := rad2W_le _

theorem L0441W_nonneg : ∀ i, 0 ≤ (L0441Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0441Wq i).toQ := by fin_cases i <;> norm_num [L0441Wq, QR.toQ]
  exact h

theorem L0441Shape : L0441Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0441Hlo : ∀ i, ((L0441Lo i).toQ : ℝ) ≤ ((L0441Cq i).toQ : ℝ) := by
  intro i
  have h : (L0441Lo i).toQ ≤ (L0441Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0441Hhi : ∀ i, ((L0441Cq i).toQ : ℝ) ≤ ((L0441Hi i).toQ : ℝ) := by
  intro i
  have h : (L0441Cq i).toQ ≤ (L0441Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0441Hwlo : ∀ i, ((L0441Cq i).toQ : ℝ) - ((L0441Lo i).toQ : ℝ) ≤ ((L0441Wq i).toQ : ℝ) := by
  intro i
  have h : (L0441Cq i).toQ - (L0441Lo i).toQ ≤ (L0441Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0441Hwhi : ∀ i, ((L0441Hi i).toQ : ℝ) - ((L0441Cq i).toQ : ℝ) ≤ ((L0441Wq i).toQ : ℝ) := by
  intro i
  have h : (L0441Hi i).toQ - (L0441Cq i).toQ ≤ (L0441Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0441Ctx : NLCtx L0441Cert :=
  mkCtx L0441Cert L0441Hlo L0441Hhi L0441Hwlo L0441Hwhi

/-- **The packed terminal accepts `L0441`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0441Term : pCheckTerm L0441W L0441Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0441TermPos : ∀ x ∈ L0441Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0441Ctx) L0441W_le L0441W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0441Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0441Shape pshapes_len)
    L0441Shape hpos hfoldPS L0441Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0441Bank {x : Fin 6 → ℝ} (hx : x ∈ L0441Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0441TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0442 -/

def L0442Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0442Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0442Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0442Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0442Cert : NLICert6 := mkRad2Cert L0442Lo L0442Hi L0442Cq L0442Wq

def L0442W : Fin 6 → PInt := rad2W L0442Cert

theorem L0442W_le : ∀ i, (L0442Cert.wq i).toQ ≤ (L0442W i).toQ := rad2W_le _

theorem L0442W_nonneg : ∀ i, 0 ≤ (L0442Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0442Wq i).toQ := by fin_cases i <;> norm_num [L0442Wq, QR.toQ]
  exact h

theorem L0442Shape : L0442Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0442Hlo : ∀ i, ((L0442Lo i).toQ : ℝ) ≤ ((L0442Cq i).toQ : ℝ) := by
  intro i
  have h : (L0442Lo i).toQ ≤ (L0442Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0442Hhi : ∀ i, ((L0442Cq i).toQ : ℝ) ≤ ((L0442Hi i).toQ : ℝ) := by
  intro i
  have h : (L0442Cq i).toQ ≤ (L0442Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0442Hwlo : ∀ i, ((L0442Cq i).toQ : ℝ) - ((L0442Lo i).toQ : ℝ) ≤ ((L0442Wq i).toQ : ℝ) := by
  intro i
  have h : (L0442Cq i).toQ - (L0442Lo i).toQ ≤ (L0442Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0442Hwhi : ∀ i, ((L0442Hi i).toQ : ℝ) - ((L0442Cq i).toQ : ℝ) ≤ ((L0442Wq i).toQ : ℝ) := by
  intro i
  have h : (L0442Hi i).toQ - (L0442Cq i).toQ ≤ (L0442Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0442Ctx : NLCtx L0442Cert :=
  mkCtx L0442Cert L0442Hlo L0442Hhi L0442Hwlo L0442Hwhi

/-- **The packed terminal accepts `L0442`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0442Term : pCheckTerm L0442W L0442Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0442TermPos : ∀ x ∈ L0442Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0442Ctx) L0442W_le L0442W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0442Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0442Shape pshapes_len)
    L0442Shape hpos hfoldPS L0442Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0442Bank {x : Fin 6 → ℝ} (hx : x ∈ L0442Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0442TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0443 -/

def L0443Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0443Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0443Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0443Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0443Cert : NLICert6 := mkRad2Cert L0443Lo L0443Hi L0443Cq L0443Wq

def L0443W : Fin 6 → PInt := rad2W L0443Cert

theorem L0443W_le : ∀ i, (L0443Cert.wq i).toQ ≤ (L0443W i).toQ := rad2W_le _

theorem L0443W_nonneg : ∀ i, 0 ≤ (L0443Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0443Wq i).toQ := by fin_cases i <;> norm_num [L0443Wq, QR.toQ]
  exact h

theorem L0443Shape : L0443Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0443Hlo : ∀ i, ((L0443Lo i).toQ : ℝ) ≤ ((L0443Cq i).toQ : ℝ) := by
  intro i
  have h : (L0443Lo i).toQ ≤ (L0443Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0443Hhi : ∀ i, ((L0443Cq i).toQ : ℝ) ≤ ((L0443Hi i).toQ : ℝ) := by
  intro i
  have h : (L0443Cq i).toQ ≤ (L0443Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0443Hwlo : ∀ i, ((L0443Cq i).toQ : ℝ) - ((L0443Lo i).toQ : ℝ) ≤ ((L0443Wq i).toQ : ℝ) := by
  intro i
  have h : (L0443Cq i).toQ - (L0443Lo i).toQ ≤ (L0443Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0443Hwhi : ∀ i, ((L0443Hi i).toQ : ℝ) - ((L0443Cq i).toQ : ℝ) ≤ ((L0443Wq i).toQ : ℝ) := by
  intro i
  have h : (L0443Hi i).toQ - (L0443Cq i).toQ ≤ (L0443Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0443Ctx : NLCtx L0443Cert :=
  mkCtx L0443Cert L0443Hlo L0443Hhi L0443Hwlo L0443Hwhi

/-- **The packed terminal accepts `L0443`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0443Term : pCheckTerm L0443W L0443Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0443TermPos : ∀ x ∈ L0443Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0443Ctx) L0443W_le L0443W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0443Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0443Shape pshapes_len)
    L0443Shape hpos hfoldPS L0443Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0443Bank {x : Fin 6 → ℝ} (hx : x ∈ L0443Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0443TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0444 -/

def L0444Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0444Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0444Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0444Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0444Cert : NLICert6 := mkRad2Cert L0444Lo L0444Hi L0444Cq L0444Wq

def L0444W : Fin 6 → PInt := rad2W L0444Cert

theorem L0444W_le : ∀ i, (L0444Cert.wq i).toQ ≤ (L0444W i).toQ := rad2W_le _

theorem L0444W_nonneg : ∀ i, 0 ≤ (L0444Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0444Wq i).toQ := by fin_cases i <;> norm_num [L0444Wq, QR.toQ]
  exact h

theorem L0444Shape : L0444Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0444Hlo : ∀ i, ((L0444Lo i).toQ : ℝ) ≤ ((L0444Cq i).toQ : ℝ) := by
  intro i
  have h : (L0444Lo i).toQ ≤ (L0444Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0444Hhi : ∀ i, ((L0444Cq i).toQ : ℝ) ≤ ((L0444Hi i).toQ : ℝ) := by
  intro i
  have h : (L0444Cq i).toQ ≤ (L0444Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0444Hwlo : ∀ i, ((L0444Cq i).toQ : ℝ) - ((L0444Lo i).toQ : ℝ) ≤ ((L0444Wq i).toQ : ℝ) := by
  intro i
  have h : (L0444Cq i).toQ - (L0444Lo i).toQ ≤ (L0444Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0444Hwhi : ∀ i, ((L0444Hi i).toQ : ℝ) - ((L0444Cq i).toQ : ℝ) ≤ ((L0444Wq i).toQ : ℝ) := by
  intro i
  have h : (L0444Hi i).toQ - (L0444Cq i).toQ ≤ (L0444Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0444Ctx : NLCtx L0444Cert :=
  mkCtx L0444Cert L0444Hlo L0444Hhi L0444Hwlo L0444Hwhi

/-- **The packed terminal accepts `L0444`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0444Term : pCheckTerm L0444W L0444Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0444TermPos : ∀ x ∈ L0444Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0444Ctx) L0444W_le L0444W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0444Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0444Shape pshapes_len)
    L0444Shape hpos hfoldPS L0444Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0444Bank {x : Fin 6 → ℝ} (hx : x ∈ L0444Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0444TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0445 -/

def L0445Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0445Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0445Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0445Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0445Cert : NLICert6 := mkRad2Cert L0445Lo L0445Hi L0445Cq L0445Wq

def L0445W : Fin 6 → PInt := rad2W L0445Cert

theorem L0445W_le : ∀ i, (L0445Cert.wq i).toQ ≤ (L0445W i).toQ := rad2W_le _

theorem L0445W_nonneg : ∀ i, 0 ≤ (L0445Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0445Wq i).toQ := by fin_cases i <;> norm_num [L0445Wq, QR.toQ]
  exact h

theorem L0445Shape : L0445Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0445Hlo : ∀ i, ((L0445Lo i).toQ : ℝ) ≤ ((L0445Cq i).toQ : ℝ) := by
  intro i
  have h : (L0445Lo i).toQ ≤ (L0445Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0445Hhi : ∀ i, ((L0445Cq i).toQ : ℝ) ≤ ((L0445Hi i).toQ : ℝ) := by
  intro i
  have h : (L0445Cq i).toQ ≤ (L0445Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0445Hwlo : ∀ i, ((L0445Cq i).toQ : ℝ) - ((L0445Lo i).toQ : ℝ) ≤ ((L0445Wq i).toQ : ℝ) := by
  intro i
  have h : (L0445Cq i).toQ - (L0445Lo i).toQ ≤ (L0445Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0445Hwhi : ∀ i, ((L0445Hi i).toQ : ℝ) - ((L0445Cq i).toQ : ℝ) ≤ ((L0445Wq i).toQ : ℝ) := by
  intro i
  have h : (L0445Hi i).toQ - (L0445Cq i).toQ ≤ (L0445Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0445Ctx : NLCtx L0445Cert :=
  mkCtx L0445Cert L0445Hlo L0445Hhi L0445Hwlo L0445Hwhi

/-- **The packed terminal accepts `L0445`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0445Term : pCheckTerm L0445W L0445Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0445TermPos : ∀ x ∈ L0445Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0445Ctx) L0445W_le L0445W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0445Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0445Shape pshapes_len)
    L0445Shape hpos hfoldPS L0445Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0445Bank {x : Fin 6 → ℝ} (hx : x ∈ L0445Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0445TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0446 -/

def L0446Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0446Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0446Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0446Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0446Cert : NLICert6 := mkRad2Cert L0446Lo L0446Hi L0446Cq L0446Wq

def L0446W : Fin 6 → PInt := rad2W L0446Cert

theorem L0446W_le : ∀ i, (L0446Cert.wq i).toQ ≤ (L0446W i).toQ := rad2W_le _

theorem L0446W_nonneg : ∀ i, 0 ≤ (L0446Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0446Wq i).toQ := by fin_cases i <;> norm_num [L0446Wq, QR.toQ]
  exact h

theorem L0446Shape : L0446Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0446Hlo : ∀ i, ((L0446Lo i).toQ : ℝ) ≤ ((L0446Cq i).toQ : ℝ) := by
  intro i
  have h : (L0446Lo i).toQ ≤ (L0446Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0446Hhi : ∀ i, ((L0446Cq i).toQ : ℝ) ≤ ((L0446Hi i).toQ : ℝ) := by
  intro i
  have h : (L0446Cq i).toQ ≤ (L0446Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0446Hwlo : ∀ i, ((L0446Cq i).toQ : ℝ) - ((L0446Lo i).toQ : ℝ) ≤ ((L0446Wq i).toQ : ℝ) := by
  intro i
  have h : (L0446Cq i).toQ - (L0446Lo i).toQ ≤ (L0446Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0446Hwhi : ∀ i, ((L0446Hi i).toQ : ℝ) - ((L0446Cq i).toQ : ℝ) ≤ ((L0446Wq i).toQ : ℝ) := by
  intro i
  have h : (L0446Hi i).toQ - (L0446Cq i).toQ ≤ (L0446Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0446Ctx : NLCtx L0446Cert :=
  mkCtx L0446Cert L0446Hlo L0446Hhi L0446Hwlo L0446Hwhi

/-- **The packed terminal accepts `L0446`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0446Term : pCheckTerm L0446W L0446Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0446TermPos : ∀ x ∈ L0446Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0446Ctx) L0446W_le L0446W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0446Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0446Shape pshapes_len)
    L0446Shape hpos hfoldPS L0446Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0446Bank {x : Fin 6 → ℝ} (hx : x ∈ L0446Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0446TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0447 -/

def L0447Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0447Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0447Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0447Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0447Cert : NLICert6 := mkRad2Cert L0447Lo L0447Hi L0447Cq L0447Wq

def L0447W : Fin 6 → PInt := rad2W L0447Cert

theorem L0447W_le : ∀ i, (L0447Cert.wq i).toQ ≤ (L0447W i).toQ := rad2W_le _

theorem L0447W_nonneg : ∀ i, 0 ≤ (L0447Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0447Wq i).toQ := by fin_cases i <;> norm_num [L0447Wq, QR.toQ]
  exact h

theorem L0447Shape : L0447Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0447Hlo : ∀ i, ((L0447Lo i).toQ : ℝ) ≤ ((L0447Cq i).toQ : ℝ) := by
  intro i
  have h : (L0447Lo i).toQ ≤ (L0447Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0447Hhi : ∀ i, ((L0447Cq i).toQ : ℝ) ≤ ((L0447Hi i).toQ : ℝ) := by
  intro i
  have h : (L0447Cq i).toQ ≤ (L0447Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0447Hwlo : ∀ i, ((L0447Cq i).toQ : ℝ) - ((L0447Lo i).toQ : ℝ) ≤ ((L0447Wq i).toQ : ℝ) := by
  intro i
  have h : (L0447Cq i).toQ - (L0447Lo i).toQ ≤ (L0447Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0447Hwhi : ∀ i, ((L0447Hi i).toQ : ℝ) - ((L0447Cq i).toQ : ℝ) ≤ ((L0447Wq i).toQ : ℝ) := by
  intro i
  have h : (L0447Hi i).toQ - (L0447Cq i).toQ ≤ (L0447Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0447Ctx : NLCtx L0447Cert :=
  mkCtx L0447Cert L0447Hlo L0447Hhi L0447Hwlo L0447Hwhi

/-- **The packed terminal accepts `L0447`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0447Term : pCheckTerm L0447W L0447Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0447TermPos : ∀ x ∈ L0447Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0447Ctx) L0447W_le L0447W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0447Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0447Shape pshapes_len)
    L0447Shape hpos hfoldPS L0447Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0447Bank {x : Fin 6 → ℝ} (hx : x ∈ L0447Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0447TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
