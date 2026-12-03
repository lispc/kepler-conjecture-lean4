/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_097 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1552 -/

def L1552Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1552Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1552Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1552Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1552Cert : NLICert6 := mkRad2Cert L1552Lo L1552Hi L1552Cq L1552Wq

def L1552W : Fin 6 → PInt := rad2W L1552Cert

theorem L1552W_le : ∀ i, (L1552Cert.wq i).toQ ≤ (L1552W i).toQ := rad2W_le _

theorem L1552W_nonneg : ∀ i, 0 ≤ (L1552Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1552Wq i).toQ := by fin_cases i <;> norm_num [L1552Wq, QR.toQ]
  exact h

theorem L1552Shape : L1552Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1552Hlo : ∀ i, ((L1552Lo i).toQ : ℝ) ≤ ((L1552Cq i).toQ : ℝ) := by
  intro i
  have h : (L1552Lo i).toQ ≤ (L1552Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1552Hhi : ∀ i, ((L1552Cq i).toQ : ℝ) ≤ ((L1552Hi i).toQ : ℝ) := by
  intro i
  have h : (L1552Cq i).toQ ≤ (L1552Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1552Hwlo : ∀ i, ((L1552Cq i).toQ : ℝ) - ((L1552Lo i).toQ : ℝ) ≤ ((L1552Wq i).toQ : ℝ) := by
  intro i
  have h : (L1552Cq i).toQ - (L1552Lo i).toQ ≤ (L1552Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1552Hwhi : ∀ i, ((L1552Hi i).toQ : ℝ) - ((L1552Cq i).toQ : ℝ) ≤ ((L1552Wq i).toQ : ℝ) := by
  intro i
  have h : (L1552Hi i).toQ - (L1552Cq i).toQ ≤ (L1552Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1552Ctx : NLCtx L1552Cert :=
  mkCtx L1552Cert L1552Hlo L1552Hhi L1552Hwlo L1552Hwhi

/-- **The packed terminal accepts `L1552`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1552Term : pCheckTerm L1552W L1552Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1552TermPos : ∀ x ∈ L1552Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1552Ctx) L1552W_le L1552W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1552Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1552Shape pshapes_len)
    L1552Shape hpos hfoldPS L1552Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1552Bank {x : Fin 6 → ℝ} (hx : x ∈ L1552Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1552TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1553 -/

def L1553Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1553Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1553Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1553Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1553Cert : NLICert6 := mkRad2Cert L1553Lo L1553Hi L1553Cq L1553Wq

def L1553W : Fin 6 → PInt := rad2W L1553Cert

theorem L1553W_le : ∀ i, (L1553Cert.wq i).toQ ≤ (L1553W i).toQ := rad2W_le _

theorem L1553W_nonneg : ∀ i, 0 ≤ (L1553Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1553Wq i).toQ := by fin_cases i <;> norm_num [L1553Wq, QR.toQ]
  exact h

theorem L1553Shape : L1553Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1553Hlo : ∀ i, ((L1553Lo i).toQ : ℝ) ≤ ((L1553Cq i).toQ : ℝ) := by
  intro i
  have h : (L1553Lo i).toQ ≤ (L1553Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1553Hhi : ∀ i, ((L1553Cq i).toQ : ℝ) ≤ ((L1553Hi i).toQ : ℝ) := by
  intro i
  have h : (L1553Cq i).toQ ≤ (L1553Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1553Hwlo : ∀ i, ((L1553Cq i).toQ : ℝ) - ((L1553Lo i).toQ : ℝ) ≤ ((L1553Wq i).toQ : ℝ) := by
  intro i
  have h : (L1553Cq i).toQ - (L1553Lo i).toQ ≤ (L1553Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1553Hwhi : ∀ i, ((L1553Hi i).toQ : ℝ) - ((L1553Cq i).toQ : ℝ) ≤ ((L1553Wq i).toQ : ℝ) := by
  intro i
  have h : (L1553Hi i).toQ - (L1553Cq i).toQ ≤ (L1553Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1553Ctx : NLCtx L1553Cert :=
  mkCtx L1553Cert L1553Hlo L1553Hhi L1553Hwlo L1553Hwhi

/-- **The packed terminal accepts `L1553`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1553Term : pCheckTerm L1553W L1553Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1553TermPos : ∀ x ∈ L1553Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1553Ctx) L1553W_le L1553W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1553Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1553Shape pshapes_len)
    L1553Shape hpos hfoldPS L1553Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1553Bank {x : Fin 6 → ℝ} (hx : x ∈ L1553Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1553TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1554 -/

def L1554Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1554Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1554Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1554Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1554Cert : NLICert6 := mkRad2Cert L1554Lo L1554Hi L1554Cq L1554Wq

def L1554W : Fin 6 → PInt := rad2W L1554Cert

theorem L1554W_le : ∀ i, (L1554Cert.wq i).toQ ≤ (L1554W i).toQ := rad2W_le _

theorem L1554W_nonneg : ∀ i, 0 ≤ (L1554Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1554Wq i).toQ := by fin_cases i <;> norm_num [L1554Wq, QR.toQ]
  exact h

theorem L1554Shape : L1554Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1554Hlo : ∀ i, ((L1554Lo i).toQ : ℝ) ≤ ((L1554Cq i).toQ : ℝ) := by
  intro i
  have h : (L1554Lo i).toQ ≤ (L1554Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1554Hhi : ∀ i, ((L1554Cq i).toQ : ℝ) ≤ ((L1554Hi i).toQ : ℝ) := by
  intro i
  have h : (L1554Cq i).toQ ≤ (L1554Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1554Hwlo : ∀ i, ((L1554Cq i).toQ : ℝ) - ((L1554Lo i).toQ : ℝ) ≤ ((L1554Wq i).toQ : ℝ) := by
  intro i
  have h : (L1554Cq i).toQ - (L1554Lo i).toQ ≤ (L1554Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1554Hwhi : ∀ i, ((L1554Hi i).toQ : ℝ) - ((L1554Cq i).toQ : ℝ) ≤ ((L1554Wq i).toQ : ℝ) := by
  intro i
  have h : (L1554Hi i).toQ - (L1554Cq i).toQ ≤ (L1554Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1554Ctx : NLCtx L1554Cert :=
  mkCtx L1554Cert L1554Hlo L1554Hhi L1554Hwlo L1554Hwhi

/-- **The packed terminal accepts `L1554`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1554Term : pCheckTerm L1554W L1554Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1554TermPos : ∀ x ∈ L1554Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1554Ctx) L1554W_le L1554W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1554Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1554Shape pshapes_len)
    L1554Shape hpos hfoldPS L1554Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1554Bank {x : Fin 6 → ℝ} (hx : x ∈ L1554Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1554TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1555 -/

def L1555Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1555Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1555Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1555Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1555Cert : NLICert6 := mkRad2Cert L1555Lo L1555Hi L1555Cq L1555Wq

def L1555W : Fin 6 → PInt := rad2W L1555Cert

theorem L1555W_le : ∀ i, (L1555Cert.wq i).toQ ≤ (L1555W i).toQ := rad2W_le _

theorem L1555W_nonneg : ∀ i, 0 ≤ (L1555Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1555Wq i).toQ := by fin_cases i <;> norm_num [L1555Wq, QR.toQ]
  exact h

theorem L1555Shape : L1555Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1555Hlo : ∀ i, ((L1555Lo i).toQ : ℝ) ≤ ((L1555Cq i).toQ : ℝ) := by
  intro i
  have h : (L1555Lo i).toQ ≤ (L1555Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1555Hhi : ∀ i, ((L1555Cq i).toQ : ℝ) ≤ ((L1555Hi i).toQ : ℝ) := by
  intro i
  have h : (L1555Cq i).toQ ≤ (L1555Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1555Hwlo : ∀ i, ((L1555Cq i).toQ : ℝ) - ((L1555Lo i).toQ : ℝ) ≤ ((L1555Wq i).toQ : ℝ) := by
  intro i
  have h : (L1555Cq i).toQ - (L1555Lo i).toQ ≤ (L1555Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1555Hwhi : ∀ i, ((L1555Hi i).toQ : ℝ) - ((L1555Cq i).toQ : ℝ) ≤ ((L1555Wq i).toQ : ℝ) := by
  intro i
  have h : (L1555Hi i).toQ - (L1555Cq i).toQ ≤ (L1555Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1555Ctx : NLCtx L1555Cert :=
  mkCtx L1555Cert L1555Hlo L1555Hhi L1555Hwlo L1555Hwhi

/-- **The packed terminal accepts `L1555`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1555Term : pCheckTerm L1555W L1555Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1555TermPos : ∀ x ∈ L1555Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1555Ctx) L1555W_le L1555W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1555Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1555Shape pshapes_len)
    L1555Shape hpos hfoldPS L1555Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1555Bank {x : Fin 6 → ℝ} (hx : x ∈ L1555Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1555TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1556 -/

def L1556Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1556Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1556Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1556Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1556Cert : NLICert6 := mkRad2Cert L1556Lo L1556Hi L1556Cq L1556Wq

def L1556W : Fin 6 → PInt := rad2W L1556Cert

theorem L1556W_le : ∀ i, (L1556Cert.wq i).toQ ≤ (L1556W i).toQ := rad2W_le _

theorem L1556W_nonneg : ∀ i, 0 ≤ (L1556Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1556Wq i).toQ := by fin_cases i <;> norm_num [L1556Wq, QR.toQ]
  exact h

theorem L1556Shape : L1556Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1556Hlo : ∀ i, ((L1556Lo i).toQ : ℝ) ≤ ((L1556Cq i).toQ : ℝ) := by
  intro i
  have h : (L1556Lo i).toQ ≤ (L1556Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1556Hhi : ∀ i, ((L1556Cq i).toQ : ℝ) ≤ ((L1556Hi i).toQ : ℝ) := by
  intro i
  have h : (L1556Cq i).toQ ≤ (L1556Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1556Hwlo : ∀ i, ((L1556Cq i).toQ : ℝ) - ((L1556Lo i).toQ : ℝ) ≤ ((L1556Wq i).toQ : ℝ) := by
  intro i
  have h : (L1556Cq i).toQ - (L1556Lo i).toQ ≤ (L1556Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1556Hwhi : ∀ i, ((L1556Hi i).toQ : ℝ) - ((L1556Cq i).toQ : ℝ) ≤ ((L1556Wq i).toQ : ℝ) := by
  intro i
  have h : (L1556Hi i).toQ - (L1556Cq i).toQ ≤ (L1556Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1556Ctx : NLCtx L1556Cert :=
  mkCtx L1556Cert L1556Hlo L1556Hhi L1556Hwlo L1556Hwhi

/-- **The packed terminal accepts `L1556`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1556Term : pCheckTerm L1556W L1556Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1556TermPos : ∀ x ∈ L1556Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1556Ctx) L1556W_le L1556W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1556Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1556Shape pshapes_len)
    L1556Shape hpos hfoldPS L1556Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1556Bank {x : Fin 6 → ℝ} (hx : x ∈ L1556Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1556TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1557 -/

def L1557Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1557Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1557Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1557Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1557Cert : NLICert6 := mkRad2Cert L1557Lo L1557Hi L1557Cq L1557Wq

def L1557W : Fin 6 → PInt := rad2W L1557Cert

theorem L1557W_le : ∀ i, (L1557Cert.wq i).toQ ≤ (L1557W i).toQ := rad2W_le _

theorem L1557W_nonneg : ∀ i, 0 ≤ (L1557Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1557Wq i).toQ := by fin_cases i <;> norm_num [L1557Wq, QR.toQ]
  exact h

theorem L1557Shape : L1557Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1557Hlo : ∀ i, ((L1557Lo i).toQ : ℝ) ≤ ((L1557Cq i).toQ : ℝ) := by
  intro i
  have h : (L1557Lo i).toQ ≤ (L1557Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1557Hhi : ∀ i, ((L1557Cq i).toQ : ℝ) ≤ ((L1557Hi i).toQ : ℝ) := by
  intro i
  have h : (L1557Cq i).toQ ≤ (L1557Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1557Hwlo : ∀ i, ((L1557Cq i).toQ : ℝ) - ((L1557Lo i).toQ : ℝ) ≤ ((L1557Wq i).toQ : ℝ) := by
  intro i
  have h : (L1557Cq i).toQ - (L1557Lo i).toQ ≤ (L1557Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1557Hwhi : ∀ i, ((L1557Hi i).toQ : ℝ) - ((L1557Cq i).toQ : ℝ) ≤ ((L1557Wq i).toQ : ℝ) := by
  intro i
  have h : (L1557Hi i).toQ - (L1557Cq i).toQ ≤ (L1557Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1557Ctx : NLCtx L1557Cert :=
  mkCtx L1557Cert L1557Hlo L1557Hhi L1557Hwlo L1557Hwhi

/-- **The packed terminal accepts `L1557`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1557Term : pCheckTerm L1557W L1557Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1557TermPos : ∀ x ∈ L1557Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1557Ctx) L1557W_le L1557W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1557Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1557Shape pshapes_len)
    L1557Shape hpos hfoldPS L1557Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1557Bank {x : Fin 6 → ℝ} (hx : x ∈ L1557Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1557TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1558 -/

def L1558Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1558Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1558Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1558Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1558Cert : NLICert6 := mkRad2Cert L1558Lo L1558Hi L1558Cq L1558Wq

def L1558W : Fin 6 → PInt := rad2W L1558Cert

theorem L1558W_le : ∀ i, (L1558Cert.wq i).toQ ≤ (L1558W i).toQ := rad2W_le _

theorem L1558W_nonneg : ∀ i, 0 ≤ (L1558Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1558Wq i).toQ := by fin_cases i <;> norm_num [L1558Wq, QR.toQ]
  exact h

theorem L1558Shape : L1558Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1558Hlo : ∀ i, ((L1558Lo i).toQ : ℝ) ≤ ((L1558Cq i).toQ : ℝ) := by
  intro i
  have h : (L1558Lo i).toQ ≤ (L1558Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1558Hhi : ∀ i, ((L1558Cq i).toQ : ℝ) ≤ ((L1558Hi i).toQ : ℝ) := by
  intro i
  have h : (L1558Cq i).toQ ≤ (L1558Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1558Hwlo : ∀ i, ((L1558Cq i).toQ : ℝ) - ((L1558Lo i).toQ : ℝ) ≤ ((L1558Wq i).toQ : ℝ) := by
  intro i
  have h : (L1558Cq i).toQ - (L1558Lo i).toQ ≤ (L1558Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1558Hwhi : ∀ i, ((L1558Hi i).toQ : ℝ) - ((L1558Cq i).toQ : ℝ) ≤ ((L1558Wq i).toQ : ℝ) := by
  intro i
  have h : (L1558Hi i).toQ - (L1558Cq i).toQ ≤ (L1558Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1558Ctx : NLCtx L1558Cert :=
  mkCtx L1558Cert L1558Hlo L1558Hhi L1558Hwlo L1558Hwhi

/-- **The packed terminal accepts `L1558`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1558Term : pCheckTerm L1558W L1558Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1558TermPos : ∀ x ∈ L1558Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1558Ctx) L1558W_le L1558W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1558Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1558Shape pshapes_len)
    L1558Shape hpos hfoldPS L1558Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1558Bank {x : Fin 6 → ℝ} (hx : x ∈ L1558Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1558TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1559 -/

def L1559Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1559Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1559Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1559Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1559Cert : NLICert6 := mkRad2Cert L1559Lo L1559Hi L1559Cq L1559Wq

def L1559W : Fin 6 → PInt := rad2W L1559Cert

theorem L1559W_le : ∀ i, (L1559Cert.wq i).toQ ≤ (L1559W i).toQ := rad2W_le _

theorem L1559W_nonneg : ∀ i, 0 ≤ (L1559Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1559Wq i).toQ := by fin_cases i <;> norm_num [L1559Wq, QR.toQ]
  exact h

theorem L1559Shape : L1559Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1559Hlo : ∀ i, ((L1559Lo i).toQ : ℝ) ≤ ((L1559Cq i).toQ : ℝ) := by
  intro i
  have h : (L1559Lo i).toQ ≤ (L1559Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1559Hhi : ∀ i, ((L1559Cq i).toQ : ℝ) ≤ ((L1559Hi i).toQ : ℝ) := by
  intro i
  have h : (L1559Cq i).toQ ≤ (L1559Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1559Hwlo : ∀ i, ((L1559Cq i).toQ : ℝ) - ((L1559Lo i).toQ : ℝ) ≤ ((L1559Wq i).toQ : ℝ) := by
  intro i
  have h : (L1559Cq i).toQ - (L1559Lo i).toQ ≤ (L1559Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1559Hwhi : ∀ i, ((L1559Hi i).toQ : ℝ) - ((L1559Cq i).toQ : ℝ) ≤ ((L1559Wq i).toQ : ℝ) := by
  intro i
  have h : (L1559Hi i).toQ - (L1559Cq i).toQ ≤ (L1559Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1559Ctx : NLCtx L1559Cert :=
  mkCtx L1559Cert L1559Hlo L1559Hhi L1559Hwlo L1559Hwhi

/-- **The packed terminal accepts `L1559`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1559Term : pCheckTerm L1559W L1559Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1559TermPos : ∀ x ∈ L1559Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1559Ctx) L1559W_le L1559W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1559Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1559Shape pshapes_len)
    L1559Shape hpos hfoldPS L1559Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1559Bank {x : Fin 6 → ℝ} (hx : x ∈ L1559Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1559TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1560 -/

def L1560Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1560Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1560Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1560Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1560Cert : NLICert6 := mkRad2Cert L1560Lo L1560Hi L1560Cq L1560Wq

def L1560W : Fin 6 → PInt := rad2W L1560Cert

theorem L1560W_le : ∀ i, (L1560Cert.wq i).toQ ≤ (L1560W i).toQ := rad2W_le _

theorem L1560W_nonneg : ∀ i, 0 ≤ (L1560Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1560Wq i).toQ := by fin_cases i <;> norm_num [L1560Wq, QR.toQ]
  exact h

theorem L1560Shape : L1560Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1560Hlo : ∀ i, ((L1560Lo i).toQ : ℝ) ≤ ((L1560Cq i).toQ : ℝ) := by
  intro i
  have h : (L1560Lo i).toQ ≤ (L1560Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1560Hhi : ∀ i, ((L1560Cq i).toQ : ℝ) ≤ ((L1560Hi i).toQ : ℝ) := by
  intro i
  have h : (L1560Cq i).toQ ≤ (L1560Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1560Hwlo : ∀ i, ((L1560Cq i).toQ : ℝ) - ((L1560Lo i).toQ : ℝ) ≤ ((L1560Wq i).toQ : ℝ) := by
  intro i
  have h : (L1560Cq i).toQ - (L1560Lo i).toQ ≤ (L1560Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1560Hwhi : ∀ i, ((L1560Hi i).toQ : ℝ) - ((L1560Cq i).toQ : ℝ) ≤ ((L1560Wq i).toQ : ℝ) := by
  intro i
  have h : (L1560Hi i).toQ - (L1560Cq i).toQ ≤ (L1560Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1560Ctx : NLCtx L1560Cert :=
  mkCtx L1560Cert L1560Hlo L1560Hhi L1560Hwlo L1560Hwhi

/-- **The packed terminal accepts `L1560`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1560Term : pCheckTerm L1560W L1560Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1560TermPos : ∀ x ∈ L1560Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1560Ctx) L1560W_le L1560W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1560Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1560Shape pshapes_len)
    L1560Shape hpos hfoldPS L1560Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1560Bank {x : Fin 6 → ℝ} (hx : x ∈ L1560Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1560TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1561 -/

def L1561Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1561Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1561Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1561Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1561Cert : NLICert6 := mkRad2Cert L1561Lo L1561Hi L1561Cq L1561Wq

def L1561W : Fin 6 → PInt := rad2W L1561Cert

theorem L1561W_le : ∀ i, (L1561Cert.wq i).toQ ≤ (L1561W i).toQ := rad2W_le _

theorem L1561W_nonneg : ∀ i, 0 ≤ (L1561Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1561Wq i).toQ := by fin_cases i <;> norm_num [L1561Wq, QR.toQ]
  exact h

theorem L1561Shape : L1561Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1561Hlo : ∀ i, ((L1561Lo i).toQ : ℝ) ≤ ((L1561Cq i).toQ : ℝ) := by
  intro i
  have h : (L1561Lo i).toQ ≤ (L1561Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1561Hhi : ∀ i, ((L1561Cq i).toQ : ℝ) ≤ ((L1561Hi i).toQ : ℝ) := by
  intro i
  have h : (L1561Cq i).toQ ≤ (L1561Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1561Hwlo : ∀ i, ((L1561Cq i).toQ : ℝ) - ((L1561Lo i).toQ : ℝ) ≤ ((L1561Wq i).toQ : ℝ) := by
  intro i
  have h : (L1561Cq i).toQ - (L1561Lo i).toQ ≤ (L1561Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1561Hwhi : ∀ i, ((L1561Hi i).toQ : ℝ) - ((L1561Cq i).toQ : ℝ) ≤ ((L1561Wq i).toQ : ℝ) := by
  intro i
  have h : (L1561Hi i).toQ - (L1561Cq i).toQ ≤ (L1561Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1561Ctx : NLCtx L1561Cert :=
  mkCtx L1561Cert L1561Hlo L1561Hhi L1561Hwlo L1561Hwhi

/-- **The packed terminal accepts `L1561`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1561Term : pCheckTerm L1561W L1561Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1561TermPos : ∀ x ∈ L1561Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1561Ctx) L1561W_le L1561W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1561Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1561Shape pshapes_len)
    L1561Shape hpos hfoldPS L1561Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1561Bank {x : Fin 6 → ℝ} (hx : x ∈ L1561Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1561TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1562 -/

def L1562Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1562Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1562Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1562Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1562Cert : NLICert6 := mkRad2Cert L1562Lo L1562Hi L1562Cq L1562Wq

def L1562W : Fin 6 → PInt := rad2W L1562Cert

theorem L1562W_le : ∀ i, (L1562Cert.wq i).toQ ≤ (L1562W i).toQ := rad2W_le _

theorem L1562W_nonneg : ∀ i, 0 ≤ (L1562Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1562Wq i).toQ := by fin_cases i <;> norm_num [L1562Wq, QR.toQ]
  exact h

theorem L1562Shape : L1562Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1562Hlo : ∀ i, ((L1562Lo i).toQ : ℝ) ≤ ((L1562Cq i).toQ : ℝ) := by
  intro i
  have h : (L1562Lo i).toQ ≤ (L1562Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1562Hhi : ∀ i, ((L1562Cq i).toQ : ℝ) ≤ ((L1562Hi i).toQ : ℝ) := by
  intro i
  have h : (L1562Cq i).toQ ≤ (L1562Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1562Hwlo : ∀ i, ((L1562Cq i).toQ : ℝ) - ((L1562Lo i).toQ : ℝ) ≤ ((L1562Wq i).toQ : ℝ) := by
  intro i
  have h : (L1562Cq i).toQ - (L1562Lo i).toQ ≤ (L1562Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1562Hwhi : ∀ i, ((L1562Hi i).toQ : ℝ) - ((L1562Cq i).toQ : ℝ) ≤ ((L1562Wq i).toQ : ℝ) := by
  intro i
  have h : (L1562Hi i).toQ - (L1562Cq i).toQ ≤ (L1562Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1562Ctx : NLCtx L1562Cert :=
  mkCtx L1562Cert L1562Hlo L1562Hhi L1562Hwlo L1562Hwhi

/-- **The packed terminal accepts `L1562`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1562Term : pCheckTerm L1562W L1562Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1562TermPos : ∀ x ∈ L1562Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1562Ctx) L1562W_le L1562W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1562Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1562Shape pshapes_len)
    L1562Shape hpos hfoldPS L1562Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1562Bank {x : Fin 6 → ℝ} (hx : x ∈ L1562Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1562TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1563 -/

def L1563Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1563Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1563Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1563Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1563Cert : NLICert6 := mkRad2Cert L1563Lo L1563Hi L1563Cq L1563Wq

def L1563W : Fin 6 → PInt := rad2W L1563Cert

theorem L1563W_le : ∀ i, (L1563Cert.wq i).toQ ≤ (L1563W i).toQ := rad2W_le _

theorem L1563W_nonneg : ∀ i, 0 ≤ (L1563Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1563Wq i).toQ := by fin_cases i <;> norm_num [L1563Wq, QR.toQ]
  exact h

theorem L1563Shape : L1563Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1563Hlo : ∀ i, ((L1563Lo i).toQ : ℝ) ≤ ((L1563Cq i).toQ : ℝ) := by
  intro i
  have h : (L1563Lo i).toQ ≤ (L1563Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1563Hhi : ∀ i, ((L1563Cq i).toQ : ℝ) ≤ ((L1563Hi i).toQ : ℝ) := by
  intro i
  have h : (L1563Cq i).toQ ≤ (L1563Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1563Hwlo : ∀ i, ((L1563Cq i).toQ : ℝ) - ((L1563Lo i).toQ : ℝ) ≤ ((L1563Wq i).toQ : ℝ) := by
  intro i
  have h : (L1563Cq i).toQ - (L1563Lo i).toQ ≤ (L1563Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1563Hwhi : ∀ i, ((L1563Hi i).toQ : ℝ) - ((L1563Cq i).toQ : ℝ) ≤ ((L1563Wq i).toQ : ℝ) := by
  intro i
  have h : (L1563Hi i).toQ - (L1563Cq i).toQ ≤ (L1563Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1563Ctx : NLCtx L1563Cert :=
  mkCtx L1563Cert L1563Hlo L1563Hhi L1563Hwlo L1563Hwhi

/-- **The packed terminal accepts `L1563`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1563Term : pCheckTerm L1563W L1563Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1563TermPos : ∀ x ∈ L1563Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1563Ctx) L1563W_le L1563W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1563Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1563Shape pshapes_len)
    L1563Shape hpos hfoldPS L1563Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1563Bank {x : Fin 6 → ℝ} (hx : x ∈ L1563Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1563TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1564 -/

def L1564Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1564Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1564Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1564Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1564Cert : NLICert6 := mkRad2Cert L1564Lo L1564Hi L1564Cq L1564Wq

def L1564W : Fin 6 → PInt := rad2W L1564Cert

theorem L1564W_le : ∀ i, (L1564Cert.wq i).toQ ≤ (L1564W i).toQ := rad2W_le _

theorem L1564W_nonneg : ∀ i, 0 ≤ (L1564Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1564Wq i).toQ := by fin_cases i <;> norm_num [L1564Wq, QR.toQ]
  exact h

theorem L1564Shape : L1564Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1564Hlo : ∀ i, ((L1564Lo i).toQ : ℝ) ≤ ((L1564Cq i).toQ : ℝ) := by
  intro i
  have h : (L1564Lo i).toQ ≤ (L1564Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1564Hhi : ∀ i, ((L1564Cq i).toQ : ℝ) ≤ ((L1564Hi i).toQ : ℝ) := by
  intro i
  have h : (L1564Cq i).toQ ≤ (L1564Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1564Hwlo : ∀ i, ((L1564Cq i).toQ : ℝ) - ((L1564Lo i).toQ : ℝ) ≤ ((L1564Wq i).toQ : ℝ) := by
  intro i
  have h : (L1564Cq i).toQ - (L1564Lo i).toQ ≤ (L1564Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1564Hwhi : ∀ i, ((L1564Hi i).toQ : ℝ) - ((L1564Cq i).toQ : ℝ) ≤ ((L1564Wq i).toQ : ℝ) := by
  intro i
  have h : (L1564Hi i).toQ - (L1564Cq i).toQ ≤ (L1564Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1564Ctx : NLCtx L1564Cert :=
  mkCtx L1564Cert L1564Hlo L1564Hhi L1564Hwlo L1564Hwhi

/-- **The packed terminal accepts `L1564`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1564Term : pCheckTerm L1564W L1564Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1564TermPos : ∀ x ∈ L1564Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1564Ctx) L1564W_le L1564W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1564Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1564Shape pshapes_len)
    L1564Shape hpos hfoldPS L1564Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1564Bank {x : Fin 6 → ℝ} (hx : x ∈ L1564Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1564TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1565 -/

def L1565Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1565Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1565Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1565Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1565Cert : NLICert6 := mkRad2Cert L1565Lo L1565Hi L1565Cq L1565Wq

def L1565W : Fin 6 → PInt := rad2W L1565Cert

theorem L1565W_le : ∀ i, (L1565Cert.wq i).toQ ≤ (L1565W i).toQ := rad2W_le _

theorem L1565W_nonneg : ∀ i, 0 ≤ (L1565Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1565Wq i).toQ := by fin_cases i <;> norm_num [L1565Wq, QR.toQ]
  exact h

theorem L1565Shape : L1565Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1565Hlo : ∀ i, ((L1565Lo i).toQ : ℝ) ≤ ((L1565Cq i).toQ : ℝ) := by
  intro i
  have h : (L1565Lo i).toQ ≤ (L1565Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1565Hhi : ∀ i, ((L1565Cq i).toQ : ℝ) ≤ ((L1565Hi i).toQ : ℝ) := by
  intro i
  have h : (L1565Cq i).toQ ≤ (L1565Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1565Hwlo : ∀ i, ((L1565Cq i).toQ : ℝ) - ((L1565Lo i).toQ : ℝ) ≤ ((L1565Wq i).toQ : ℝ) := by
  intro i
  have h : (L1565Cq i).toQ - (L1565Lo i).toQ ≤ (L1565Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1565Hwhi : ∀ i, ((L1565Hi i).toQ : ℝ) - ((L1565Cq i).toQ : ℝ) ≤ ((L1565Wq i).toQ : ℝ) := by
  intro i
  have h : (L1565Hi i).toQ - (L1565Cq i).toQ ≤ (L1565Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1565Ctx : NLCtx L1565Cert :=
  mkCtx L1565Cert L1565Hlo L1565Hhi L1565Hwlo L1565Hwhi

/-- **The packed terminal accepts `L1565`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1565Term : pCheckTerm L1565W L1565Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1565TermPos : ∀ x ∈ L1565Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1565Ctx) L1565W_le L1565W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1565Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1565Shape pshapes_len)
    L1565Shape hpos hfoldPS L1565Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1565Bank {x : Fin 6 → ℝ} (hx : x ∈ L1565Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1565TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1566 -/

def L1566Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1566Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1566Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1566Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1566Cert : NLICert6 := mkRad2Cert L1566Lo L1566Hi L1566Cq L1566Wq

def L1566W : Fin 6 → PInt := rad2W L1566Cert

theorem L1566W_le : ∀ i, (L1566Cert.wq i).toQ ≤ (L1566W i).toQ := rad2W_le _

theorem L1566W_nonneg : ∀ i, 0 ≤ (L1566Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1566Wq i).toQ := by fin_cases i <;> norm_num [L1566Wq, QR.toQ]
  exact h

theorem L1566Shape : L1566Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1566Hlo : ∀ i, ((L1566Lo i).toQ : ℝ) ≤ ((L1566Cq i).toQ : ℝ) := by
  intro i
  have h : (L1566Lo i).toQ ≤ (L1566Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1566Hhi : ∀ i, ((L1566Cq i).toQ : ℝ) ≤ ((L1566Hi i).toQ : ℝ) := by
  intro i
  have h : (L1566Cq i).toQ ≤ (L1566Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1566Hwlo : ∀ i, ((L1566Cq i).toQ : ℝ) - ((L1566Lo i).toQ : ℝ) ≤ ((L1566Wq i).toQ : ℝ) := by
  intro i
  have h : (L1566Cq i).toQ - (L1566Lo i).toQ ≤ (L1566Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1566Hwhi : ∀ i, ((L1566Hi i).toQ : ℝ) - ((L1566Cq i).toQ : ℝ) ≤ ((L1566Wq i).toQ : ℝ) := by
  intro i
  have h : (L1566Hi i).toQ - (L1566Cq i).toQ ≤ (L1566Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1566Ctx : NLCtx L1566Cert :=
  mkCtx L1566Cert L1566Hlo L1566Hhi L1566Hwlo L1566Hwhi

/-- **The packed terminal accepts `L1566`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1566Term : pCheckTerm L1566W L1566Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1566TermPos : ∀ x ∈ L1566Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1566Ctx) L1566W_le L1566W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1566Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1566Shape pshapes_len)
    L1566Shape hpos hfoldPS L1566Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1566Bank {x : Fin 6 → ℝ} (hx : x ∈ L1566Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1566TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1567 -/

def L1567Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1567Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1567Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1567Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1567Cert : NLICert6 := mkRad2Cert L1567Lo L1567Hi L1567Cq L1567Wq

def L1567W : Fin 6 → PInt := rad2W L1567Cert

theorem L1567W_le : ∀ i, (L1567Cert.wq i).toQ ≤ (L1567W i).toQ := rad2W_le _

theorem L1567W_nonneg : ∀ i, 0 ≤ (L1567Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1567Wq i).toQ := by fin_cases i <;> norm_num [L1567Wq, QR.toQ]
  exact h

theorem L1567Shape : L1567Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1567Hlo : ∀ i, ((L1567Lo i).toQ : ℝ) ≤ ((L1567Cq i).toQ : ℝ) := by
  intro i
  have h : (L1567Lo i).toQ ≤ (L1567Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1567Hhi : ∀ i, ((L1567Cq i).toQ : ℝ) ≤ ((L1567Hi i).toQ : ℝ) := by
  intro i
  have h : (L1567Cq i).toQ ≤ (L1567Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1567Hwlo : ∀ i, ((L1567Cq i).toQ : ℝ) - ((L1567Lo i).toQ : ℝ) ≤ ((L1567Wq i).toQ : ℝ) := by
  intro i
  have h : (L1567Cq i).toQ - (L1567Lo i).toQ ≤ (L1567Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1567Hwhi : ∀ i, ((L1567Hi i).toQ : ℝ) - ((L1567Cq i).toQ : ℝ) ≤ ((L1567Wq i).toQ : ℝ) := by
  intro i
  have h : (L1567Hi i).toQ - (L1567Cq i).toQ ≤ (L1567Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1567Ctx : NLCtx L1567Cert :=
  mkCtx L1567Cert L1567Hlo L1567Hhi L1567Hwlo L1567Hwhi

/-- **The packed terminal accepts `L1567`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1567Term : pCheckTerm L1567W L1567Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1567TermPos : ∀ x ∈ L1567Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1567Ctx) L1567W_le L1567W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1567Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1567Shape pshapes_len)
    L1567Shape hpos hfoldPS L1567Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1567Bank {x : Fin 6 → ℝ} (hx : x ∈ L1567Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1567TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
