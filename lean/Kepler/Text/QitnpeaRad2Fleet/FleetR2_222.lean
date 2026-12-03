/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_222 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3552 -/

def L3552Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L3552Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3552Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(48691 : Int), 19999⟩]
def L3552Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3552Cert : NLICert6 := mkRad2Cert L3552Lo L3552Hi L3552Cq L3552Wq

def L3552W : Fin 6 → PInt := rad2W L3552Cert

theorem L3552W_le : ∀ i, (L3552Cert.wq i).toQ ≤ (L3552W i).toQ := rad2W_le _

theorem L3552W_nonneg : ∀ i, 0 ≤ (L3552Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3552Wq i).toQ := by fin_cases i <;> norm_num [L3552Wq, QR.toQ]
  exact h

theorem L3552Shape : L3552Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3552Hlo : ∀ i, ((L3552Lo i).toQ : ℝ) ≤ ((L3552Cq i).toQ : ℝ) := by
  intro i
  have h : (L3552Lo i).toQ ≤ (L3552Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3552Hhi : ∀ i, ((L3552Cq i).toQ : ℝ) ≤ ((L3552Hi i).toQ : ℝ) := by
  intro i
  have h : (L3552Cq i).toQ ≤ (L3552Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3552Hwlo : ∀ i, ((L3552Cq i).toQ : ℝ) - ((L3552Lo i).toQ : ℝ) ≤ ((L3552Wq i).toQ : ℝ) := by
  intro i
  have h : (L3552Cq i).toQ - (L3552Lo i).toQ ≤ (L3552Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3552Hwhi : ∀ i, ((L3552Hi i).toQ : ℝ) - ((L3552Cq i).toQ : ℝ) ≤ ((L3552Wq i).toQ : ℝ) := by
  intro i
  have h : (L3552Hi i).toQ - (L3552Cq i).toQ ≤ (L3552Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3552Ctx : NLCtx L3552Cert :=
  mkCtx L3552Cert L3552Hlo L3552Hhi L3552Hwlo L3552Hwhi

/-- **The packed terminal accepts `L3552`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3552Term : pCheckTerm L3552W L3552Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3552TermPos : ∀ x ∈ L3552Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3552Ctx) L3552W_le L3552W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3552Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3552Shape pshapes_len)
    L3552Shape hpos hfoldPS L3552Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3552Bank {x : Fin 6 → ℝ} (hx : x ∈ L3552Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3552TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3553 -/

def L3553Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3553Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L3553Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(237661 : Int), 99999⟩]
def L3553Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3553Cert : NLICert6 := mkRad2Cert L3553Lo L3553Hi L3553Cq L3553Wq

def L3553W : Fin 6 → PInt := rad2W L3553Cert

theorem L3553W_le : ∀ i, (L3553Cert.wq i).toQ ≤ (L3553W i).toQ := rad2W_le _

theorem L3553W_nonneg : ∀ i, 0 ≤ (L3553Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3553Wq i).toQ := by fin_cases i <;> norm_num [L3553Wq, QR.toQ]
  exact h

theorem L3553Shape : L3553Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3553Hlo : ∀ i, ((L3553Lo i).toQ : ℝ) ≤ ((L3553Cq i).toQ : ℝ) := by
  intro i
  have h : (L3553Lo i).toQ ≤ (L3553Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3553Hhi : ∀ i, ((L3553Cq i).toQ : ℝ) ≤ ((L3553Hi i).toQ : ℝ) := by
  intro i
  have h : (L3553Cq i).toQ ≤ (L3553Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3553Hwlo : ∀ i, ((L3553Cq i).toQ : ℝ) - ((L3553Lo i).toQ : ℝ) ≤ ((L3553Wq i).toQ : ℝ) := by
  intro i
  have h : (L3553Cq i).toQ - (L3553Lo i).toQ ≤ (L3553Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3553Hwhi : ∀ i, ((L3553Hi i).toQ : ℝ) - ((L3553Cq i).toQ : ℝ) ≤ ((L3553Wq i).toQ : ℝ) := by
  intro i
  have h : (L3553Hi i).toQ - (L3553Cq i).toQ ≤ (L3553Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3553Ctx : NLCtx L3553Cert :=
  mkCtx L3553Cert L3553Hlo L3553Hhi L3553Hwlo L3553Hwhi

/-- **The packed terminal accepts `L3553`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3553Term : pCheckTerm L3553W L3553Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3553TermPos : ∀ x ∈ L3553Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3553Ctx) L3553W_le L3553W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3553Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3553Shape pshapes_len)
    L3553Shape hpos hfoldPS L3553Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3553Bank {x : Fin 6 → ℝ} (hx : x ∈ L3553Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3553TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3554 -/

def L3554Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L3554Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3554Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(48691 : Int), 19999⟩]
def L3554Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3554Cert : NLICert6 := mkRad2Cert L3554Lo L3554Hi L3554Cq L3554Wq

def L3554W : Fin 6 → PInt := rad2W L3554Cert

theorem L3554W_le : ∀ i, (L3554Cert.wq i).toQ ≤ (L3554W i).toQ := rad2W_le _

theorem L3554W_nonneg : ∀ i, 0 ≤ (L3554Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3554Wq i).toQ := by fin_cases i <;> norm_num [L3554Wq, QR.toQ]
  exact h

theorem L3554Shape : L3554Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3554Hlo : ∀ i, ((L3554Lo i).toQ : ℝ) ≤ ((L3554Cq i).toQ : ℝ) := by
  intro i
  have h : (L3554Lo i).toQ ≤ (L3554Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3554Hhi : ∀ i, ((L3554Cq i).toQ : ℝ) ≤ ((L3554Hi i).toQ : ℝ) := by
  intro i
  have h : (L3554Cq i).toQ ≤ (L3554Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3554Hwlo : ∀ i, ((L3554Cq i).toQ : ℝ) - ((L3554Lo i).toQ : ℝ) ≤ ((L3554Wq i).toQ : ℝ) := by
  intro i
  have h : (L3554Cq i).toQ - (L3554Lo i).toQ ≤ (L3554Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3554Hwhi : ∀ i, ((L3554Hi i).toQ : ℝ) - ((L3554Cq i).toQ : ℝ) ≤ ((L3554Wq i).toQ : ℝ) := by
  intro i
  have h : (L3554Hi i).toQ - (L3554Cq i).toQ ≤ (L3554Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3554Ctx : NLCtx L3554Cert :=
  mkCtx L3554Cert L3554Hlo L3554Hhi L3554Hwlo L3554Hwhi

/-- **The packed terminal accepts `L3554`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3554Term : pCheckTerm L3554W L3554Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3554TermPos : ∀ x ∈ L3554Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3554Ctx) L3554W_le L3554W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3554Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3554Shape pshapes_len)
    L3554Shape hpos hfoldPS L3554Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3554Bank {x : Fin 6 → ℝ} (hx : x ∈ L3554Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3554TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3555 -/

def L3555Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3555Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L3555Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(237661 : Int), 99999⟩]
def L3555Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3555Cert : NLICert6 := mkRad2Cert L3555Lo L3555Hi L3555Cq L3555Wq

def L3555W : Fin 6 → PInt := rad2W L3555Cert

theorem L3555W_le : ∀ i, (L3555Cert.wq i).toQ ≤ (L3555W i).toQ := rad2W_le _

theorem L3555W_nonneg : ∀ i, 0 ≤ (L3555Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3555Wq i).toQ := by fin_cases i <;> norm_num [L3555Wq, QR.toQ]
  exact h

theorem L3555Shape : L3555Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3555Hlo : ∀ i, ((L3555Lo i).toQ : ℝ) ≤ ((L3555Cq i).toQ : ℝ) := by
  intro i
  have h : (L3555Lo i).toQ ≤ (L3555Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3555Hhi : ∀ i, ((L3555Cq i).toQ : ℝ) ≤ ((L3555Hi i).toQ : ℝ) := by
  intro i
  have h : (L3555Cq i).toQ ≤ (L3555Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3555Hwlo : ∀ i, ((L3555Cq i).toQ : ℝ) - ((L3555Lo i).toQ : ℝ) ≤ ((L3555Wq i).toQ : ℝ) := by
  intro i
  have h : (L3555Cq i).toQ - (L3555Lo i).toQ ≤ (L3555Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3555Hwhi : ∀ i, ((L3555Hi i).toQ : ℝ) - ((L3555Cq i).toQ : ℝ) ≤ ((L3555Wq i).toQ : ℝ) := by
  intro i
  have h : (L3555Hi i).toQ - (L3555Cq i).toQ ≤ (L3555Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3555Ctx : NLCtx L3555Cert :=
  mkCtx L3555Cert L3555Hlo L3555Hhi L3555Hwlo L3555Hwhi

/-- **The packed terminal accepts `L3555`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3555Term : pCheckTerm L3555W L3555Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3555TermPos : ∀ x ∈ L3555Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3555Ctx) L3555W_le L3555W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3555Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3555Shape pshapes_len)
    L3555Shape hpos hfoldPS L3555Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3555Bank {x : Fin 6 → ℝ} (hx : x ∈ L3555Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3555TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3556 -/

def L3556Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L3556Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3556Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(48691 : Int), 19999⟩]
def L3556Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3556Cert : NLICert6 := mkRad2Cert L3556Lo L3556Hi L3556Cq L3556Wq

def L3556W : Fin 6 → PInt := rad2W L3556Cert

theorem L3556W_le : ∀ i, (L3556Cert.wq i).toQ ≤ (L3556W i).toQ := rad2W_le _

theorem L3556W_nonneg : ∀ i, 0 ≤ (L3556Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3556Wq i).toQ := by fin_cases i <;> norm_num [L3556Wq, QR.toQ]
  exact h

theorem L3556Shape : L3556Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3556Hlo : ∀ i, ((L3556Lo i).toQ : ℝ) ≤ ((L3556Cq i).toQ : ℝ) := by
  intro i
  have h : (L3556Lo i).toQ ≤ (L3556Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3556Hhi : ∀ i, ((L3556Cq i).toQ : ℝ) ≤ ((L3556Hi i).toQ : ℝ) := by
  intro i
  have h : (L3556Cq i).toQ ≤ (L3556Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3556Hwlo : ∀ i, ((L3556Cq i).toQ : ℝ) - ((L3556Lo i).toQ : ℝ) ≤ ((L3556Wq i).toQ : ℝ) := by
  intro i
  have h : (L3556Cq i).toQ - (L3556Lo i).toQ ≤ (L3556Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3556Hwhi : ∀ i, ((L3556Hi i).toQ : ℝ) - ((L3556Cq i).toQ : ℝ) ≤ ((L3556Wq i).toQ : ℝ) := by
  intro i
  have h : (L3556Hi i).toQ - (L3556Cq i).toQ ≤ (L3556Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3556Ctx : NLCtx L3556Cert :=
  mkCtx L3556Cert L3556Hlo L3556Hhi L3556Hwlo L3556Hwhi

/-- **The packed terminal accepts `L3556`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3556Term : pCheckTerm L3556W L3556Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3556TermPos : ∀ x ∈ L3556Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3556Ctx) L3556W_le L3556W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3556Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3556Shape pshapes_len)
    L3556Shape hpos hfoldPS L3556Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3556Bank {x : Fin 6 → ℝ} (hx : x ∈ L3556Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3556TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3557 -/

def L3557Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3557Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3557Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3557Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3557Cert : NLICert6 := mkRad2Cert L3557Lo L3557Hi L3557Cq L3557Wq

def L3557W : Fin 6 → PInt := rad2W L3557Cert

theorem L3557W_le : ∀ i, (L3557Cert.wq i).toQ ≤ (L3557W i).toQ := rad2W_le _

theorem L3557W_nonneg : ∀ i, 0 ≤ (L3557Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3557Wq i).toQ := by fin_cases i <;> norm_num [L3557Wq, QR.toQ]
  exact h

theorem L3557Shape : L3557Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3557Hlo : ∀ i, ((L3557Lo i).toQ : ℝ) ≤ ((L3557Cq i).toQ : ℝ) := by
  intro i
  have h : (L3557Lo i).toQ ≤ (L3557Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3557Hhi : ∀ i, ((L3557Cq i).toQ : ℝ) ≤ ((L3557Hi i).toQ : ℝ) := by
  intro i
  have h : (L3557Cq i).toQ ≤ (L3557Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3557Hwlo : ∀ i, ((L3557Cq i).toQ : ℝ) - ((L3557Lo i).toQ : ℝ) ≤ ((L3557Wq i).toQ : ℝ) := by
  intro i
  have h : (L3557Cq i).toQ - (L3557Lo i).toQ ≤ (L3557Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3557Hwhi : ∀ i, ((L3557Hi i).toQ : ℝ) - ((L3557Cq i).toQ : ℝ) ≤ ((L3557Wq i).toQ : ℝ) := by
  intro i
  have h : (L3557Hi i).toQ - (L3557Cq i).toQ ≤ (L3557Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3557Ctx : NLCtx L3557Cert :=
  mkCtx L3557Cert L3557Hlo L3557Hhi L3557Hwlo L3557Hwhi

/-- **The packed terminal accepts `L3557`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3557Term : pCheckTerm L3557W L3557Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3557TermPos : ∀ x ∈ L3557Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3557Ctx) L3557W_le L3557W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3557Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3557Shape pshapes_len)
    L3557Shape hpos hfoldPS L3557Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3557Bank {x : Fin 6 → ℝ} (hx : x ∈ L3557Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3557TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3558 -/

def L3558Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3558Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3558Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3558Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3558Cert : NLICert6 := mkRad2Cert L3558Lo L3558Hi L3558Cq L3558Wq

def L3558W : Fin 6 → PInt := rad2W L3558Cert

theorem L3558W_le : ∀ i, (L3558Cert.wq i).toQ ≤ (L3558W i).toQ := rad2W_le _

theorem L3558W_nonneg : ∀ i, 0 ≤ (L3558Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3558Wq i).toQ := by fin_cases i <;> norm_num [L3558Wq, QR.toQ]
  exact h

theorem L3558Shape : L3558Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3558Hlo : ∀ i, ((L3558Lo i).toQ : ℝ) ≤ ((L3558Cq i).toQ : ℝ) := by
  intro i
  have h : (L3558Lo i).toQ ≤ (L3558Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3558Hhi : ∀ i, ((L3558Cq i).toQ : ℝ) ≤ ((L3558Hi i).toQ : ℝ) := by
  intro i
  have h : (L3558Cq i).toQ ≤ (L3558Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3558Hwlo : ∀ i, ((L3558Cq i).toQ : ℝ) - ((L3558Lo i).toQ : ℝ) ≤ ((L3558Wq i).toQ : ℝ) := by
  intro i
  have h : (L3558Cq i).toQ - (L3558Lo i).toQ ≤ (L3558Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3558Hwhi : ∀ i, ((L3558Hi i).toQ : ℝ) - ((L3558Cq i).toQ : ℝ) ≤ ((L3558Wq i).toQ : ℝ) := by
  intro i
  have h : (L3558Hi i).toQ - (L3558Cq i).toQ ≤ (L3558Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3558Ctx : NLCtx L3558Cert :=
  mkCtx L3558Cert L3558Hlo L3558Hhi L3558Hwlo L3558Hwhi

/-- **The packed terminal accepts `L3558`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3558Term : pCheckTerm L3558W L3558Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3558TermPos : ∀ x ∈ L3558Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3558Ctx) L3558W_le L3558W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3558Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3558Shape pshapes_len)
    L3558Shape hpos hfoldPS L3558Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3558Bank {x : Fin 6 → ℝ} (hx : x ∈ L3558Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3558TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3559 -/

def L3559Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3559Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3559Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3559Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3559Cert : NLICert6 := mkRad2Cert L3559Lo L3559Hi L3559Cq L3559Wq

def L3559W : Fin 6 → PInt := rad2W L3559Cert

theorem L3559W_le : ∀ i, (L3559Cert.wq i).toQ ≤ (L3559W i).toQ := rad2W_le _

theorem L3559W_nonneg : ∀ i, 0 ≤ (L3559Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3559Wq i).toQ := by fin_cases i <;> norm_num [L3559Wq, QR.toQ]
  exact h

theorem L3559Shape : L3559Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3559Hlo : ∀ i, ((L3559Lo i).toQ : ℝ) ≤ ((L3559Cq i).toQ : ℝ) := by
  intro i
  have h : (L3559Lo i).toQ ≤ (L3559Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3559Hhi : ∀ i, ((L3559Cq i).toQ : ℝ) ≤ ((L3559Hi i).toQ : ℝ) := by
  intro i
  have h : (L3559Cq i).toQ ≤ (L3559Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3559Hwlo : ∀ i, ((L3559Cq i).toQ : ℝ) - ((L3559Lo i).toQ : ℝ) ≤ ((L3559Wq i).toQ : ℝ) := by
  intro i
  have h : (L3559Cq i).toQ - (L3559Lo i).toQ ≤ (L3559Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3559Hwhi : ∀ i, ((L3559Hi i).toQ : ℝ) - ((L3559Cq i).toQ : ℝ) ≤ ((L3559Wq i).toQ : ℝ) := by
  intro i
  have h : (L3559Hi i).toQ - (L3559Cq i).toQ ≤ (L3559Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3559Ctx : NLCtx L3559Cert :=
  mkCtx L3559Cert L3559Hlo L3559Hhi L3559Hwlo L3559Hwhi

/-- **The packed terminal accepts `L3559`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3559Term : pCheckTerm L3559W L3559Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3559TermPos : ∀ x ∈ L3559Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3559Ctx) L3559W_le L3559W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3559Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3559Shape pshapes_len)
    L3559Shape hpos hfoldPS L3559Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3559Bank {x : Fin 6 → ℝ} (hx : x ∈ L3559Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3559TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3560 -/

def L3560Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3560Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(22897 : Int), 9999⟩]
def L3560Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(226073 : Int), 99999⟩]
def L3560Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3560Cert : NLICert6 := mkRad2Cert L3560Lo L3560Hi L3560Cq L3560Wq

def L3560W : Fin 6 → PInt := rad2W L3560Cert

theorem L3560W_le : ∀ i, (L3560Cert.wq i).toQ ≤ (L3560W i).toQ := rad2W_le _

theorem L3560W_nonneg : ∀ i, 0 ≤ (L3560Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3560Wq i).toQ := by fin_cases i <;> norm_num [L3560Wq, QR.toQ]
  exact h

theorem L3560Shape : L3560Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3560Hlo : ∀ i, ((L3560Lo i).toQ : ℝ) ≤ ((L3560Cq i).toQ : ℝ) := by
  intro i
  have h : (L3560Lo i).toQ ≤ (L3560Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3560Hhi : ∀ i, ((L3560Cq i).toQ : ℝ) ≤ ((L3560Hi i).toQ : ℝ) := by
  intro i
  have h : (L3560Cq i).toQ ≤ (L3560Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3560Hwlo : ∀ i, ((L3560Cq i).toQ : ℝ) - ((L3560Lo i).toQ : ℝ) ≤ ((L3560Wq i).toQ : ℝ) := by
  intro i
  have h : (L3560Cq i).toQ - (L3560Lo i).toQ ≤ (L3560Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3560Hwhi : ∀ i, ((L3560Hi i).toQ : ℝ) - ((L3560Cq i).toQ : ℝ) ≤ ((L3560Wq i).toQ : ℝ) := by
  intro i
  have h : (L3560Hi i).toQ - (L3560Cq i).toQ ≤ (L3560Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3560Ctx : NLCtx L3560Cert :=
  mkCtx L3560Cert L3560Hlo L3560Hhi L3560Hwlo L3560Hwhi

/-- **The packed terminal accepts `L3560`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3560Term : pCheckTerm L3560W L3560Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3560TermPos : ∀ x ∈ L3560Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3560Ctx) L3560W_le L3560W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3560Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3560Shape pshapes_len)
    L3560Shape hpos hfoldPS L3560Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3560Bank {x : Fin 6 → ℝ} (hx : x ∈ L3560Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3560TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3561 -/

def L3561Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3561Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3561Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(231867 : Int), 99999⟩]
def L3561Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3561Cert : NLICert6 := mkRad2Cert L3561Lo L3561Hi L3561Cq L3561Wq

def L3561W : Fin 6 → PInt := rad2W L3561Cert

theorem L3561W_le : ∀ i, (L3561Cert.wq i).toQ ≤ (L3561W i).toQ := rad2W_le _

theorem L3561W_nonneg : ∀ i, 0 ≤ (L3561Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3561Wq i).toQ := by fin_cases i <;> norm_num [L3561Wq, QR.toQ]
  exact h

theorem L3561Shape : L3561Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3561Hlo : ∀ i, ((L3561Lo i).toQ : ℝ) ≤ ((L3561Cq i).toQ : ℝ) := by
  intro i
  have h : (L3561Lo i).toQ ≤ (L3561Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3561Hhi : ∀ i, ((L3561Cq i).toQ : ℝ) ≤ ((L3561Hi i).toQ : ℝ) := by
  intro i
  have h : (L3561Cq i).toQ ≤ (L3561Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3561Hwlo : ∀ i, ((L3561Cq i).toQ : ℝ) - ((L3561Lo i).toQ : ℝ) ≤ ((L3561Wq i).toQ : ℝ) := by
  intro i
  have h : (L3561Cq i).toQ - (L3561Lo i).toQ ≤ (L3561Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3561Hwhi : ∀ i, ((L3561Hi i).toQ : ℝ) - ((L3561Cq i).toQ : ℝ) ≤ ((L3561Wq i).toQ : ℝ) := by
  intro i
  have h : (L3561Hi i).toQ - (L3561Cq i).toQ ≤ (L3561Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3561Ctx : NLCtx L3561Cert :=
  mkCtx L3561Cert L3561Hlo L3561Hhi L3561Hwlo L3561Hwhi

/-- **The packed terminal accepts `L3561`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3561Term : pCheckTerm L3561W L3561Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3561TermPos : ∀ x ∈ L3561Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3561Ctx) L3561W_le L3561W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3561Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3561Shape pshapes_len)
    L3561Shape hpos hfoldPS L3561Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3561Bank {x : Fin 6 → ℝ} (hx : x ∈ L3561Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3561TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3562 -/

def L3562Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3562Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(22897 : Int), 9999⟩]
def L3562Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(226073 : Int), 99999⟩]
def L3562Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3562Cert : NLICert6 := mkRad2Cert L3562Lo L3562Hi L3562Cq L3562Wq

def L3562W : Fin 6 → PInt := rad2W L3562Cert

theorem L3562W_le : ∀ i, (L3562Cert.wq i).toQ ≤ (L3562W i).toQ := rad2W_le _

theorem L3562W_nonneg : ∀ i, 0 ≤ (L3562Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3562Wq i).toQ := by fin_cases i <;> norm_num [L3562Wq, QR.toQ]
  exact h

theorem L3562Shape : L3562Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3562Hlo : ∀ i, ((L3562Lo i).toQ : ℝ) ≤ ((L3562Cq i).toQ : ℝ) := by
  intro i
  have h : (L3562Lo i).toQ ≤ (L3562Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3562Hhi : ∀ i, ((L3562Cq i).toQ : ℝ) ≤ ((L3562Hi i).toQ : ℝ) := by
  intro i
  have h : (L3562Cq i).toQ ≤ (L3562Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3562Hwlo : ∀ i, ((L3562Cq i).toQ : ℝ) - ((L3562Lo i).toQ : ℝ) ≤ ((L3562Wq i).toQ : ℝ) := by
  intro i
  have h : (L3562Cq i).toQ - (L3562Lo i).toQ ≤ (L3562Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3562Hwhi : ∀ i, ((L3562Hi i).toQ : ℝ) - ((L3562Cq i).toQ : ℝ) ≤ ((L3562Wq i).toQ : ℝ) := by
  intro i
  have h : (L3562Hi i).toQ - (L3562Cq i).toQ ≤ (L3562Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3562Ctx : NLCtx L3562Cert :=
  mkCtx L3562Cert L3562Hlo L3562Hhi L3562Hwlo L3562Hwhi

/-- **The packed terminal accepts `L3562`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3562Term : pCheckTerm L3562W L3562Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3562TermPos : ∀ x ∈ L3562Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3562Ctx) L3562W_le L3562W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3562Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3562Shape pshapes_len)
    L3562Shape hpos hfoldPS L3562Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3562Bank {x : Fin 6 → ℝ} (hx : x ∈ L3562Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3562TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3563 -/

def L3563Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3563Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3563Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(231867 : Int), 99999⟩]
def L3563Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3563Cert : NLICert6 := mkRad2Cert L3563Lo L3563Hi L3563Cq L3563Wq

def L3563W : Fin 6 → PInt := rad2W L3563Cert

theorem L3563W_le : ∀ i, (L3563Cert.wq i).toQ ≤ (L3563W i).toQ := rad2W_le _

theorem L3563W_nonneg : ∀ i, 0 ≤ (L3563Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3563Wq i).toQ := by fin_cases i <;> norm_num [L3563Wq, QR.toQ]
  exact h

theorem L3563Shape : L3563Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3563Hlo : ∀ i, ((L3563Lo i).toQ : ℝ) ≤ ((L3563Cq i).toQ : ℝ) := by
  intro i
  have h : (L3563Lo i).toQ ≤ (L3563Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3563Hhi : ∀ i, ((L3563Cq i).toQ : ℝ) ≤ ((L3563Hi i).toQ : ℝ) := by
  intro i
  have h : (L3563Cq i).toQ ≤ (L3563Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3563Hwlo : ∀ i, ((L3563Cq i).toQ : ℝ) - ((L3563Lo i).toQ : ℝ) ≤ ((L3563Wq i).toQ : ℝ) := by
  intro i
  have h : (L3563Cq i).toQ - (L3563Lo i).toQ ≤ (L3563Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3563Hwhi : ∀ i, ((L3563Hi i).toQ : ℝ) - ((L3563Cq i).toQ : ℝ) ≤ ((L3563Wq i).toQ : ℝ) := by
  intro i
  have h : (L3563Hi i).toQ - (L3563Cq i).toQ ≤ (L3563Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3563Ctx : NLCtx L3563Cert :=
  mkCtx L3563Cert L3563Hlo L3563Hhi L3563Hwlo L3563Hwhi

/-- **The packed terminal accepts `L3563`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3563Term : pCheckTerm L3563W L3563Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3563TermPos : ∀ x ∈ L3563Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3563Ctx) L3563W_le L3563W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3563Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3563Shape pshapes_len)
    L3563Shape hpos hfoldPS L3563Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3563Bank {x : Fin 6 → ℝ} (hx : x ∈ L3563Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3563TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3564 -/

def L3564Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3564Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(22897 : Int), 9999⟩]
def L3564Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(226073 : Int), 99999⟩]
def L3564Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3564Cert : NLICert6 := mkRad2Cert L3564Lo L3564Hi L3564Cq L3564Wq

def L3564W : Fin 6 → PInt := rad2W L3564Cert

theorem L3564W_le : ∀ i, (L3564Cert.wq i).toQ ≤ (L3564W i).toQ := rad2W_le _

theorem L3564W_nonneg : ∀ i, 0 ≤ (L3564Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3564Wq i).toQ := by fin_cases i <;> norm_num [L3564Wq, QR.toQ]
  exact h

theorem L3564Shape : L3564Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3564Hlo : ∀ i, ((L3564Lo i).toQ : ℝ) ≤ ((L3564Cq i).toQ : ℝ) := by
  intro i
  have h : (L3564Lo i).toQ ≤ (L3564Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3564Hhi : ∀ i, ((L3564Cq i).toQ : ℝ) ≤ ((L3564Hi i).toQ : ℝ) := by
  intro i
  have h : (L3564Cq i).toQ ≤ (L3564Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3564Hwlo : ∀ i, ((L3564Cq i).toQ : ℝ) - ((L3564Lo i).toQ : ℝ) ≤ ((L3564Wq i).toQ : ℝ) := by
  intro i
  have h : (L3564Cq i).toQ - (L3564Lo i).toQ ≤ (L3564Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3564Hwhi : ∀ i, ((L3564Hi i).toQ : ℝ) - ((L3564Cq i).toQ : ℝ) ≤ ((L3564Wq i).toQ : ℝ) := by
  intro i
  have h : (L3564Hi i).toQ - (L3564Cq i).toQ ≤ (L3564Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3564Ctx : NLCtx L3564Cert :=
  mkCtx L3564Cert L3564Hlo L3564Hhi L3564Hwlo L3564Hwhi

/-- **The packed terminal accepts `L3564`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3564Term : pCheckTerm L3564W L3564Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3564TermPos : ∀ x ∈ L3564Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3564Ctx) L3564W_le L3564W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3564Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3564Shape pshapes_len)
    L3564Shape hpos hfoldPS L3564Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3564Bank {x : Fin 6 → ℝ} (hx : x ∈ L3564Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3564TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3565 -/

def L3565Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3565Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3565Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(231867 : Int), 99999⟩]
def L3565Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3565Cert : NLICert6 := mkRad2Cert L3565Lo L3565Hi L3565Cq L3565Wq

def L3565W : Fin 6 → PInt := rad2W L3565Cert

theorem L3565W_le : ∀ i, (L3565Cert.wq i).toQ ≤ (L3565W i).toQ := rad2W_le _

theorem L3565W_nonneg : ∀ i, 0 ≤ (L3565Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3565Wq i).toQ := by fin_cases i <;> norm_num [L3565Wq, QR.toQ]
  exact h

theorem L3565Shape : L3565Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3565Hlo : ∀ i, ((L3565Lo i).toQ : ℝ) ≤ ((L3565Cq i).toQ : ℝ) := by
  intro i
  have h : (L3565Lo i).toQ ≤ (L3565Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3565Hhi : ∀ i, ((L3565Cq i).toQ : ℝ) ≤ ((L3565Hi i).toQ : ℝ) := by
  intro i
  have h : (L3565Cq i).toQ ≤ (L3565Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3565Hwlo : ∀ i, ((L3565Cq i).toQ : ℝ) - ((L3565Lo i).toQ : ℝ) ≤ ((L3565Wq i).toQ : ℝ) := by
  intro i
  have h : (L3565Cq i).toQ - (L3565Lo i).toQ ≤ (L3565Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3565Hwhi : ∀ i, ((L3565Hi i).toQ : ℝ) - ((L3565Cq i).toQ : ℝ) ≤ ((L3565Wq i).toQ : ℝ) := by
  intro i
  have h : (L3565Hi i).toQ - (L3565Cq i).toQ ≤ (L3565Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3565Ctx : NLCtx L3565Cert :=
  mkCtx L3565Cert L3565Hlo L3565Hhi L3565Hwlo L3565Hwhi

/-- **The packed terminal accepts `L3565`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3565Term : pCheckTerm L3565W L3565Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3565TermPos : ∀ x ∈ L3565Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3565Ctx) L3565W_le L3565W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3565Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3565Shape pshapes_len)
    L3565Shape hpos hfoldPS L3565Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3565Bank {x : Fin 6 → ℝ} (hx : x ∈ L3565Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3565TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3566 -/

def L3566Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3566Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(22897 : Int), 9999⟩]
def L3566Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(226073 : Int), 99999⟩]
def L3566Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3566Cert : NLICert6 := mkRad2Cert L3566Lo L3566Hi L3566Cq L3566Wq

def L3566W : Fin 6 → PInt := rad2W L3566Cert

theorem L3566W_le : ∀ i, (L3566Cert.wq i).toQ ≤ (L3566W i).toQ := rad2W_le _

theorem L3566W_nonneg : ∀ i, 0 ≤ (L3566Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3566Wq i).toQ := by fin_cases i <;> norm_num [L3566Wq, QR.toQ]
  exact h

theorem L3566Shape : L3566Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3566Hlo : ∀ i, ((L3566Lo i).toQ : ℝ) ≤ ((L3566Cq i).toQ : ℝ) := by
  intro i
  have h : (L3566Lo i).toQ ≤ (L3566Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3566Hhi : ∀ i, ((L3566Cq i).toQ : ℝ) ≤ ((L3566Hi i).toQ : ℝ) := by
  intro i
  have h : (L3566Cq i).toQ ≤ (L3566Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3566Hwlo : ∀ i, ((L3566Cq i).toQ : ℝ) - ((L3566Lo i).toQ : ℝ) ≤ ((L3566Wq i).toQ : ℝ) := by
  intro i
  have h : (L3566Cq i).toQ - (L3566Lo i).toQ ≤ (L3566Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3566Hwhi : ∀ i, ((L3566Hi i).toQ : ℝ) - ((L3566Cq i).toQ : ℝ) ≤ ((L3566Wq i).toQ : ℝ) := by
  intro i
  have h : (L3566Hi i).toQ - (L3566Cq i).toQ ≤ (L3566Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3566Ctx : NLCtx L3566Cert :=
  mkCtx L3566Cert L3566Hlo L3566Hhi L3566Hwlo L3566Hwhi

/-- **The packed terminal accepts `L3566`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3566Term : pCheckTerm L3566W L3566Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3566TermPos : ∀ x ∈ L3566Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3566Ctx) L3566W_le L3566W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3566Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3566Shape pshapes_len)
    L3566Shape hpos hfoldPS L3566Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3566Bank {x : Fin 6 → ℝ} (hx : x ∈ L3566Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3566TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3567 -/

def L3567Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3567Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3567Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(231867 : Int), 99999⟩]
def L3567Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3567Cert : NLICert6 := mkRad2Cert L3567Lo L3567Hi L3567Cq L3567Wq

def L3567W : Fin 6 → PInt := rad2W L3567Cert

theorem L3567W_le : ∀ i, (L3567Cert.wq i).toQ ≤ (L3567W i).toQ := rad2W_le _

theorem L3567W_nonneg : ∀ i, 0 ≤ (L3567Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3567Wq i).toQ := by fin_cases i <;> norm_num [L3567Wq, QR.toQ]
  exact h

theorem L3567Shape : L3567Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3567Hlo : ∀ i, ((L3567Lo i).toQ : ℝ) ≤ ((L3567Cq i).toQ : ℝ) := by
  intro i
  have h : (L3567Lo i).toQ ≤ (L3567Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3567Hhi : ∀ i, ((L3567Cq i).toQ : ℝ) ≤ ((L3567Hi i).toQ : ℝ) := by
  intro i
  have h : (L3567Cq i).toQ ≤ (L3567Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3567Hwlo : ∀ i, ((L3567Cq i).toQ : ℝ) - ((L3567Lo i).toQ : ℝ) ≤ ((L3567Wq i).toQ : ℝ) := by
  intro i
  have h : (L3567Cq i).toQ - (L3567Lo i).toQ ≤ (L3567Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3567Hwhi : ∀ i, ((L3567Hi i).toQ : ℝ) - ((L3567Cq i).toQ : ℝ) ≤ ((L3567Wq i).toQ : ℝ) := by
  intro i
  have h : (L3567Hi i).toQ - (L3567Cq i).toQ ≤ (L3567Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3567Ctx : NLCtx L3567Cert :=
  mkCtx L3567Cert L3567Hlo L3567Hhi L3567Hwlo L3567Hwhi

/-- **The packed terminal accepts `L3567`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3567Term : pCheckTerm L3567W L3567Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3567TermPos : ∀ x ∈ L3567Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3567Ctx) L3567W_le L3567W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3567Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3567Shape pshapes_len)
    L3567Shape hpos hfoldPS L3567Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3567Bank {x : Fin 6 → ℝ} (hx : x ∈ L3567Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3567TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
