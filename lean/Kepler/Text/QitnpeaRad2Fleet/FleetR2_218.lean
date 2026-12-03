/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_218 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3488 -/

def L3488Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3488Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3488Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3488Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3488Cert : NLICert6 := mkRad2Cert L3488Lo L3488Hi L3488Cq L3488Wq

def L3488W : Fin 6 → PInt := rad2W L3488Cert

theorem L3488W_le : ∀ i, (L3488Cert.wq i).toQ ≤ (L3488W i).toQ := rad2W_le _

theorem L3488W_nonneg : ∀ i, 0 ≤ (L3488Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3488Wq i).toQ := by fin_cases i <;> norm_num [L3488Wq, QR.toQ]
  exact h

theorem L3488Shape : L3488Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3488Hlo : ∀ i, ((L3488Lo i).toQ : ℝ) ≤ ((L3488Cq i).toQ : ℝ) := by
  intro i
  have h : (L3488Lo i).toQ ≤ (L3488Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3488Hhi : ∀ i, ((L3488Cq i).toQ : ℝ) ≤ ((L3488Hi i).toQ : ℝ) := by
  intro i
  have h : (L3488Cq i).toQ ≤ (L3488Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3488Hwlo : ∀ i, ((L3488Cq i).toQ : ℝ) - ((L3488Lo i).toQ : ℝ) ≤ ((L3488Wq i).toQ : ℝ) := by
  intro i
  have h : (L3488Cq i).toQ - (L3488Lo i).toQ ≤ (L3488Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3488Hwhi : ∀ i, ((L3488Hi i).toQ : ℝ) - ((L3488Cq i).toQ : ℝ) ≤ ((L3488Wq i).toQ : ℝ) := by
  intro i
  have h : (L3488Hi i).toQ - (L3488Cq i).toQ ≤ (L3488Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3488Ctx : NLCtx L3488Cert :=
  mkCtx L3488Cert L3488Hlo L3488Hhi L3488Hwlo L3488Hwhi

/-- **The packed terminal accepts `L3488`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3488Term : pCheckTerm L3488W L3488Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3488TermPos : ∀ x ∈ L3488Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3488Ctx) L3488W_le L3488W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3488Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3488Shape pshapes_len)
    L3488Shape hpos hfoldPS L3488Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3488Bank {x : Fin 6 → ℝ} (hx : x ∈ L3488Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3488TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3489 -/

def L3489Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3489Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3489Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3489Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3489Cert : NLICert6 := mkRad2Cert L3489Lo L3489Hi L3489Cq L3489Wq

def L3489W : Fin 6 → PInt := rad2W L3489Cert

theorem L3489W_le : ∀ i, (L3489Cert.wq i).toQ ≤ (L3489W i).toQ := rad2W_le _

theorem L3489W_nonneg : ∀ i, 0 ≤ (L3489Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3489Wq i).toQ := by fin_cases i <;> norm_num [L3489Wq, QR.toQ]
  exact h

theorem L3489Shape : L3489Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3489Hlo : ∀ i, ((L3489Lo i).toQ : ℝ) ≤ ((L3489Cq i).toQ : ℝ) := by
  intro i
  have h : (L3489Lo i).toQ ≤ (L3489Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3489Hhi : ∀ i, ((L3489Cq i).toQ : ℝ) ≤ ((L3489Hi i).toQ : ℝ) := by
  intro i
  have h : (L3489Cq i).toQ ≤ (L3489Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3489Hwlo : ∀ i, ((L3489Cq i).toQ : ℝ) - ((L3489Lo i).toQ : ℝ) ≤ ((L3489Wq i).toQ : ℝ) := by
  intro i
  have h : (L3489Cq i).toQ - (L3489Lo i).toQ ≤ (L3489Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3489Hwhi : ∀ i, ((L3489Hi i).toQ : ℝ) - ((L3489Cq i).toQ : ℝ) ≤ ((L3489Wq i).toQ : ℝ) := by
  intro i
  have h : (L3489Hi i).toQ - (L3489Cq i).toQ ≤ (L3489Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3489Ctx : NLCtx L3489Cert :=
  mkCtx L3489Cert L3489Hlo L3489Hhi L3489Hwlo L3489Hwhi

/-- **The packed terminal accepts `L3489`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3489Term : pCheckTerm L3489W L3489Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3489TermPos : ∀ x ∈ L3489Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3489Ctx) L3489W_le L3489W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3489Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3489Shape pshapes_len)
    L3489Shape hpos hfoldPS L3489Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3489Bank {x : Fin 6 → ℝ} (hx : x ∈ L3489Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3489TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3490 -/

def L3490Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3490Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3490Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3490Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3490Cert : NLICert6 := mkRad2Cert L3490Lo L3490Hi L3490Cq L3490Wq

def L3490W : Fin 6 → PInt := rad2W L3490Cert

theorem L3490W_le : ∀ i, (L3490Cert.wq i).toQ ≤ (L3490W i).toQ := rad2W_le _

theorem L3490W_nonneg : ∀ i, 0 ≤ (L3490Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3490Wq i).toQ := by fin_cases i <;> norm_num [L3490Wq, QR.toQ]
  exact h

theorem L3490Shape : L3490Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3490Hlo : ∀ i, ((L3490Lo i).toQ : ℝ) ≤ ((L3490Cq i).toQ : ℝ) := by
  intro i
  have h : (L3490Lo i).toQ ≤ (L3490Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3490Hhi : ∀ i, ((L3490Cq i).toQ : ℝ) ≤ ((L3490Hi i).toQ : ℝ) := by
  intro i
  have h : (L3490Cq i).toQ ≤ (L3490Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3490Hwlo : ∀ i, ((L3490Cq i).toQ : ℝ) - ((L3490Lo i).toQ : ℝ) ≤ ((L3490Wq i).toQ : ℝ) := by
  intro i
  have h : (L3490Cq i).toQ - (L3490Lo i).toQ ≤ (L3490Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3490Hwhi : ∀ i, ((L3490Hi i).toQ : ℝ) - ((L3490Cq i).toQ : ℝ) ≤ ((L3490Wq i).toQ : ℝ) := by
  intro i
  have h : (L3490Hi i).toQ - (L3490Cq i).toQ ≤ (L3490Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3490Ctx : NLCtx L3490Cert :=
  mkCtx L3490Cert L3490Hlo L3490Hhi L3490Hwlo L3490Hwhi

/-- **The packed terminal accepts `L3490`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3490Term : pCheckTerm L3490W L3490Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3490TermPos : ∀ x ∈ L3490Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3490Ctx) L3490W_le L3490W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3490Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3490Shape pshapes_len)
    L3490Shape hpos hfoldPS L3490Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3490Bank {x : Fin 6 → ℝ} (hx : x ∈ L3490Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3490TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3491 -/

def L3491Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3491Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3491Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3491Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3491Cert : NLICert6 := mkRad2Cert L3491Lo L3491Hi L3491Cq L3491Wq

def L3491W : Fin 6 → PInt := rad2W L3491Cert

theorem L3491W_le : ∀ i, (L3491Cert.wq i).toQ ≤ (L3491W i).toQ := rad2W_le _

theorem L3491W_nonneg : ∀ i, 0 ≤ (L3491Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3491Wq i).toQ := by fin_cases i <;> norm_num [L3491Wq, QR.toQ]
  exact h

theorem L3491Shape : L3491Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3491Hlo : ∀ i, ((L3491Lo i).toQ : ℝ) ≤ ((L3491Cq i).toQ : ℝ) := by
  intro i
  have h : (L3491Lo i).toQ ≤ (L3491Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3491Hhi : ∀ i, ((L3491Cq i).toQ : ℝ) ≤ ((L3491Hi i).toQ : ℝ) := by
  intro i
  have h : (L3491Cq i).toQ ≤ (L3491Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3491Hwlo : ∀ i, ((L3491Cq i).toQ : ℝ) - ((L3491Lo i).toQ : ℝ) ≤ ((L3491Wq i).toQ : ℝ) := by
  intro i
  have h : (L3491Cq i).toQ - (L3491Lo i).toQ ≤ (L3491Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3491Hwhi : ∀ i, ((L3491Hi i).toQ : ℝ) - ((L3491Cq i).toQ : ℝ) ≤ ((L3491Wq i).toQ : ℝ) := by
  intro i
  have h : (L3491Hi i).toQ - (L3491Cq i).toQ ≤ (L3491Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3491Ctx : NLCtx L3491Cert :=
  mkCtx L3491Cert L3491Hlo L3491Hhi L3491Hwlo L3491Hwhi

/-- **The packed terminal accepts `L3491`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3491Term : pCheckTerm L3491W L3491Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3491TermPos : ∀ x ∈ L3491Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3491Ctx) L3491W_le L3491W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3491Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3491Shape pshapes_len)
    L3491Shape hpos hfoldPS L3491Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3491Bank {x : Fin 6 → ℝ} (hx : x ∈ L3491Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3491TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3492 -/

def L3492Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3492Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3492Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3492Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3492Cert : NLICert6 := mkRad2Cert L3492Lo L3492Hi L3492Cq L3492Wq

def L3492W : Fin 6 → PInt := rad2W L3492Cert

theorem L3492W_le : ∀ i, (L3492Cert.wq i).toQ ≤ (L3492W i).toQ := rad2W_le _

theorem L3492W_nonneg : ∀ i, 0 ≤ (L3492Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3492Wq i).toQ := by fin_cases i <;> norm_num [L3492Wq, QR.toQ]
  exact h

theorem L3492Shape : L3492Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3492Hlo : ∀ i, ((L3492Lo i).toQ : ℝ) ≤ ((L3492Cq i).toQ : ℝ) := by
  intro i
  have h : (L3492Lo i).toQ ≤ (L3492Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3492Hhi : ∀ i, ((L3492Cq i).toQ : ℝ) ≤ ((L3492Hi i).toQ : ℝ) := by
  intro i
  have h : (L3492Cq i).toQ ≤ (L3492Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3492Hwlo : ∀ i, ((L3492Cq i).toQ : ℝ) - ((L3492Lo i).toQ : ℝ) ≤ ((L3492Wq i).toQ : ℝ) := by
  intro i
  have h : (L3492Cq i).toQ - (L3492Lo i).toQ ≤ (L3492Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3492Hwhi : ∀ i, ((L3492Hi i).toQ : ℝ) - ((L3492Cq i).toQ : ℝ) ≤ ((L3492Wq i).toQ : ℝ) := by
  intro i
  have h : (L3492Hi i).toQ - (L3492Cq i).toQ ≤ (L3492Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3492Ctx : NLCtx L3492Cert :=
  mkCtx L3492Cert L3492Hlo L3492Hhi L3492Hwlo L3492Hwhi

/-- **The packed terminal accepts `L3492`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3492Term : pCheckTerm L3492W L3492Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3492TermPos : ∀ x ∈ L3492Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3492Ctx) L3492W_le L3492W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3492Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3492Shape pshapes_len)
    L3492Shape hpos hfoldPS L3492Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3492Bank {x : Fin 6 → ℝ} (hx : x ∈ L3492Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3492TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3493 -/

def L3493Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3493Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3493Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3493Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3493Cert : NLICert6 := mkRad2Cert L3493Lo L3493Hi L3493Cq L3493Wq

def L3493W : Fin 6 → PInt := rad2W L3493Cert

theorem L3493W_le : ∀ i, (L3493Cert.wq i).toQ ≤ (L3493W i).toQ := rad2W_le _

theorem L3493W_nonneg : ∀ i, 0 ≤ (L3493Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3493Wq i).toQ := by fin_cases i <;> norm_num [L3493Wq, QR.toQ]
  exact h

theorem L3493Shape : L3493Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3493Hlo : ∀ i, ((L3493Lo i).toQ : ℝ) ≤ ((L3493Cq i).toQ : ℝ) := by
  intro i
  have h : (L3493Lo i).toQ ≤ (L3493Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3493Hhi : ∀ i, ((L3493Cq i).toQ : ℝ) ≤ ((L3493Hi i).toQ : ℝ) := by
  intro i
  have h : (L3493Cq i).toQ ≤ (L3493Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3493Hwlo : ∀ i, ((L3493Cq i).toQ : ℝ) - ((L3493Lo i).toQ : ℝ) ≤ ((L3493Wq i).toQ : ℝ) := by
  intro i
  have h : (L3493Cq i).toQ - (L3493Lo i).toQ ≤ (L3493Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3493Hwhi : ∀ i, ((L3493Hi i).toQ : ℝ) - ((L3493Cq i).toQ : ℝ) ≤ ((L3493Wq i).toQ : ℝ) := by
  intro i
  have h : (L3493Hi i).toQ - (L3493Cq i).toQ ≤ (L3493Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3493Ctx : NLCtx L3493Cert :=
  mkCtx L3493Cert L3493Hlo L3493Hhi L3493Hwlo L3493Hwhi

/-- **The packed terminal accepts `L3493`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3493Term : pCheckTerm L3493W L3493Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3493TermPos : ∀ x ∈ L3493Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3493Ctx) L3493W_le L3493W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3493Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3493Shape pshapes_len)
    L3493Shape hpos hfoldPS L3493Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3493Bank {x : Fin 6 → ℝ} (hx : x ∈ L3493Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3493TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3494 -/

def L3494Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3494Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3494Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L3494Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3494Cert : NLICert6 := mkRad2Cert L3494Lo L3494Hi L3494Cq L3494Wq

def L3494W : Fin 6 → PInt := rad2W L3494Cert

theorem L3494W_le : ∀ i, (L3494Cert.wq i).toQ ≤ (L3494W i).toQ := rad2W_le _

theorem L3494W_nonneg : ∀ i, 0 ≤ (L3494Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3494Wq i).toQ := by fin_cases i <;> norm_num [L3494Wq, QR.toQ]
  exact h

theorem L3494Shape : L3494Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3494Hlo : ∀ i, ((L3494Lo i).toQ : ℝ) ≤ ((L3494Cq i).toQ : ℝ) := by
  intro i
  have h : (L3494Lo i).toQ ≤ (L3494Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3494Hhi : ∀ i, ((L3494Cq i).toQ : ℝ) ≤ ((L3494Hi i).toQ : ℝ) := by
  intro i
  have h : (L3494Cq i).toQ ≤ (L3494Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3494Hwlo : ∀ i, ((L3494Cq i).toQ : ℝ) - ((L3494Lo i).toQ : ℝ) ≤ ((L3494Wq i).toQ : ℝ) := by
  intro i
  have h : (L3494Cq i).toQ - (L3494Lo i).toQ ≤ (L3494Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3494Hwhi : ∀ i, ((L3494Hi i).toQ : ℝ) - ((L3494Cq i).toQ : ℝ) ≤ ((L3494Wq i).toQ : ℝ) := by
  intro i
  have h : (L3494Hi i).toQ - (L3494Cq i).toQ ≤ (L3494Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3494Ctx : NLCtx L3494Cert :=
  mkCtx L3494Cert L3494Hlo L3494Hhi L3494Hwlo L3494Hwhi

/-- **The packed terminal accepts `L3494`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3494Term : pCheckTerm L3494W L3494Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3494TermPos : ∀ x ∈ L3494Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3494Ctx) L3494W_le L3494W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3494Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3494Shape pshapes_len)
    L3494Shape hpos hfoldPS L3494Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3494Bank {x : Fin 6 → ℝ} (hx : x ∈ L3494Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3494TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3495 -/

def L3495Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3495Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3495Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L3495Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3495Cert : NLICert6 := mkRad2Cert L3495Lo L3495Hi L3495Cq L3495Wq

def L3495W : Fin 6 → PInt := rad2W L3495Cert

theorem L3495W_le : ∀ i, (L3495Cert.wq i).toQ ≤ (L3495W i).toQ := rad2W_le _

theorem L3495W_nonneg : ∀ i, 0 ≤ (L3495Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3495Wq i).toQ := by fin_cases i <;> norm_num [L3495Wq, QR.toQ]
  exact h

theorem L3495Shape : L3495Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3495Hlo : ∀ i, ((L3495Lo i).toQ : ℝ) ≤ ((L3495Cq i).toQ : ℝ) := by
  intro i
  have h : (L3495Lo i).toQ ≤ (L3495Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3495Hhi : ∀ i, ((L3495Cq i).toQ : ℝ) ≤ ((L3495Hi i).toQ : ℝ) := by
  intro i
  have h : (L3495Cq i).toQ ≤ (L3495Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3495Hwlo : ∀ i, ((L3495Cq i).toQ : ℝ) - ((L3495Lo i).toQ : ℝ) ≤ ((L3495Wq i).toQ : ℝ) := by
  intro i
  have h : (L3495Cq i).toQ - (L3495Lo i).toQ ≤ (L3495Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3495Hwhi : ∀ i, ((L3495Hi i).toQ : ℝ) - ((L3495Cq i).toQ : ℝ) ≤ ((L3495Wq i).toQ : ℝ) := by
  intro i
  have h : (L3495Hi i).toQ - (L3495Cq i).toQ ≤ (L3495Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3495Ctx : NLCtx L3495Cert :=
  mkCtx L3495Cert L3495Hlo L3495Hhi L3495Hwlo L3495Hwhi

/-- **The packed terminal accepts `L3495`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3495Term : pCheckTerm L3495W L3495Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3495TermPos : ∀ x ∈ L3495Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3495Ctx) L3495W_le L3495W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3495Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3495Shape pshapes_len)
    L3495Shape hpos hfoldPS L3495Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3495Bank {x : Fin 6 → ℝ} (hx : x ∈ L3495Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3495TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3496 -/

def L3496Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3496Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3496Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3496Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3496Cert : NLICert6 := mkRad2Cert L3496Lo L3496Hi L3496Cq L3496Wq

def L3496W : Fin 6 → PInt := rad2W L3496Cert

theorem L3496W_le : ∀ i, (L3496Cert.wq i).toQ ≤ (L3496W i).toQ := rad2W_le _

theorem L3496W_nonneg : ∀ i, 0 ≤ (L3496Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3496Wq i).toQ := by fin_cases i <;> norm_num [L3496Wq, QR.toQ]
  exact h

theorem L3496Shape : L3496Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3496Hlo : ∀ i, ((L3496Lo i).toQ : ℝ) ≤ ((L3496Cq i).toQ : ℝ) := by
  intro i
  have h : (L3496Lo i).toQ ≤ (L3496Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3496Hhi : ∀ i, ((L3496Cq i).toQ : ℝ) ≤ ((L3496Hi i).toQ : ℝ) := by
  intro i
  have h : (L3496Cq i).toQ ≤ (L3496Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3496Hwlo : ∀ i, ((L3496Cq i).toQ : ℝ) - ((L3496Lo i).toQ : ℝ) ≤ ((L3496Wq i).toQ : ℝ) := by
  intro i
  have h : (L3496Cq i).toQ - (L3496Lo i).toQ ≤ (L3496Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3496Hwhi : ∀ i, ((L3496Hi i).toQ : ℝ) - ((L3496Cq i).toQ : ℝ) ≤ ((L3496Wq i).toQ : ℝ) := by
  intro i
  have h : (L3496Hi i).toQ - (L3496Cq i).toQ ≤ (L3496Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3496Ctx : NLCtx L3496Cert :=
  mkCtx L3496Cert L3496Hlo L3496Hhi L3496Hwlo L3496Hwhi

/-- **The packed terminal accepts `L3496`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3496Term : pCheckTerm L3496W L3496Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3496TermPos : ∀ x ∈ L3496Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3496Ctx) L3496W_le L3496W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3496Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3496Shape pshapes_len)
    L3496Shape hpos hfoldPS L3496Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3496Bank {x : Fin 6 → ℝ} (hx : x ∈ L3496Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3496TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3497 -/

def L3497Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3497Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3497Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3497Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3497Cert : NLICert6 := mkRad2Cert L3497Lo L3497Hi L3497Cq L3497Wq

def L3497W : Fin 6 → PInt := rad2W L3497Cert

theorem L3497W_le : ∀ i, (L3497Cert.wq i).toQ ≤ (L3497W i).toQ := rad2W_le _

theorem L3497W_nonneg : ∀ i, 0 ≤ (L3497Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3497Wq i).toQ := by fin_cases i <;> norm_num [L3497Wq, QR.toQ]
  exact h

theorem L3497Shape : L3497Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3497Hlo : ∀ i, ((L3497Lo i).toQ : ℝ) ≤ ((L3497Cq i).toQ : ℝ) := by
  intro i
  have h : (L3497Lo i).toQ ≤ (L3497Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3497Hhi : ∀ i, ((L3497Cq i).toQ : ℝ) ≤ ((L3497Hi i).toQ : ℝ) := by
  intro i
  have h : (L3497Cq i).toQ ≤ (L3497Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3497Hwlo : ∀ i, ((L3497Cq i).toQ : ℝ) - ((L3497Lo i).toQ : ℝ) ≤ ((L3497Wq i).toQ : ℝ) := by
  intro i
  have h : (L3497Cq i).toQ - (L3497Lo i).toQ ≤ (L3497Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3497Hwhi : ∀ i, ((L3497Hi i).toQ : ℝ) - ((L3497Cq i).toQ : ℝ) ≤ ((L3497Wq i).toQ : ℝ) := by
  intro i
  have h : (L3497Hi i).toQ - (L3497Cq i).toQ ≤ (L3497Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3497Ctx : NLCtx L3497Cert :=
  mkCtx L3497Cert L3497Hlo L3497Hhi L3497Hwlo L3497Hwhi

/-- **The packed terminal accepts `L3497`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3497Term : pCheckTerm L3497W L3497Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3497TermPos : ∀ x ∈ L3497Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3497Ctx) L3497W_le L3497W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3497Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3497Shape pshapes_len)
    L3497Shape hpos hfoldPS L3497Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3497Bank {x : Fin 6 → ℝ} (hx : x ∈ L3497Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3497TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3498 -/

def L3498Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3498Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3498Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3498Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3498Cert : NLICert6 := mkRad2Cert L3498Lo L3498Hi L3498Cq L3498Wq

def L3498W : Fin 6 → PInt := rad2W L3498Cert

theorem L3498W_le : ∀ i, (L3498Cert.wq i).toQ ≤ (L3498W i).toQ := rad2W_le _

theorem L3498W_nonneg : ∀ i, 0 ≤ (L3498Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3498Wq i).toQ := by fin_cases i <;> norm_num [L3498Wq, QR.toQ]
  exact h

theorem L3498Shape : L3498Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3498Hlo : ∀ i, ((L3498Lo i).toQ : ℝ) ≤ ((L3498Cq i).toQ : ℝ) := by
  intro i
  have h : (L3498Lo i).toQ ≤ (L3498Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3498Hhi : ∀ i, ((L3498Cq i).toQ : ℝ) ≤ ((L3498Hi i).toQ : ℝ) := by
  intro i
  have h : (L3498Cq i).toQ ≤ (L3498Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3498Hwlo : ∀ i, ((L3498Cq i).toQ : ℝ) - ((L3498Lo i).toQ : ℝ) ≤ ((L3498Wq i).toQ : ℝ) := by
  intro i
  have h : (L3498Cq i).toQ - (L3498Lo i).toQ ≤ (L3498Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3498Hwhi : ∀ i, ((L3498Hi i).toQ : ℝ) - ((L3498Cq i).toQ : ℝ) ≤ ((L3498Wq i).toQ : ℝ) := by
  intro i
  have h : (L3498Hi i).toQ - (L3498Cq i).toQ ≤ (L3498Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3498Ctx : NLCtx L3498Cert :=
  mkCtx L3498Cert L3498Hlo L3498Hhi L3498Hwlo L3498Hwhi

/-- **The packed terminal accepts `L3498`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3498Term : pCheckTerm L3498W L3498Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3498TermPos : ∀ x ∈ L3498Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3498Ctx) L3498W_le L3498W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3498Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3498Shape pshapes_len)
    L3498Shape hpos hfoldPS L3498Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3498Bank {x : Fin 6 → ℝ} (hx : x ∈ L3498Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3498TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3499 -/

def L3499Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3499Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3499Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3499Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3499Cert : NLICert6 := mkRad2Cert L3499Lo L3499Hi L3499Cq L3499Wq

def L3499W : Fin 6 → PInt := rad2W L3499Cert

theorem L3499W_le : ∀ i, (L3499Cert.wq i).toQ ≤ (L3499W i).toQ := rad2W_le _

theorem L3499W_nonneg : ∀ i, 0 ≤ (L3499Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3499Wq i).toQ := by fin_cases i <;> norm_num [L3499Wq, QR.toQ]
  exact h

theorem L3499Shape : L3499Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3499Hlo : ∀ i, ((L3499Lo i).toQ : ℝ) ≤ ((L3499Cq i).toQ : ℝ) := by
  intro i
  have h : (L3499Lo i).toQ ≤ (L3499Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3499Hhi : ∀ i, ((L3499Cq i).toQ : ℝ) ≤ ((L3499Hi i).toQ : ℝ) := by
  intro i
  have h : (L3499Cq i).toQ ≤ (L3499Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3499Hwlo : ∀ i, ((L3499Cq i).toQ : ℝ) - ((L3499Lo i).toQ : ℝ) ≤ ((L3499Wq i).toQ : ℝ) := by
  intro i
  have h : (L3499Cq i).toQ - (L3499Lo i).toQ ≤ (L3499Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3499Hwhi : ∀ i, ((L3499Hi i).toQ : ℝ) - ((L3499Cq i).toQ : ℝ) ≤ ((L3499Wq i).toQ : ℝ) := by
  intro i
  have h : (L3499Hi i).toQ - (L3499Cq i).toQ ≤ (L3499Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3499Ctx : NLCtx L3499Cert :=
  mkCtx L3499Cert L3499Hlo L3499Hhi L3499Hwlo L3499Hwhi

/-- **The packed terminal accepts `L3499`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3499Term : pCheckTerm L3499W L3499Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3499TermPos : ∀ x ∈ L3499Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3499Ctx) L3499W_le L3499W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3499Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3499Shape pshapes_len)
    L3499Shape hpos hfoldPS L3499Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3499Bank {x : Fin 6 → ℝ} (hx : x ∈ L3499Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3499TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3500 -/

def L3500Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3500Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3500Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L3500Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3500Cert : NLICert6 := mkRad2Cert L3500Lo L3500Hi L3500Cq L3500Wq

def L3500W : Fin 6 → PInt := rad2W L3500Cert

theorem L3500W_le : ∀ i, (L3500Cert.wq i).toQ ≤ (L3500W i).toQ := rad2W_le _

theorem L3500W_nonneg : ∀ i, 0 ≤ (L3500Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3500Wq i).toQ := by fin_cases i <;> norm_num [L3500Wq, QR.toQ]
  exact h

theorem L3500Shape : L3500Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3500Hlo : ∀ i, ((L3500Lo i).toQ : ℝ) ≤ ((L3500Cq i).toQ : ℝ) := by
  intro i
  have h : (L3500Lo i).toQ ≤ (L3500Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3500Hhi : ∀ i, ((L3500Cq i).toQ : ℝ) ≤ ((L3500Hi i).toQ : ℝ) := by
  intro i
  have h : (L3500Cq i).toQ ≤ (L3500Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3500Hwlo : ∀ i, ((L3500Cq i).toQ : ℝ) - ((L3500Lo i).toQ : ℝ) ≤ ((L3500Wq i).toQ : ℝ) := by
  intro i
  have h : (L3500Cq i).toQ - (L3500Lo i).toQ ≤ (L3500Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3500Hwhi : ∀ i, ((L3500Hi i).toQ : ℝ) - ((L3500Cq i).toQ : ℝ) ≤ ((L3500Wq i).toQ : ℝ) := by
  intro i
  have h : (L3500Hi i).toQ - (L3500Cq i).toQ ≤ (L3500Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3500Ctx : NLCtx L3500Cert :=
  mkCtx L3500Cert L3500Hlo L3500Hhi L3500Hwlo L3500Hwhi

/-- **The packed terminal accepts `L3500`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3500Term : pCheckTerm L3500W L3500Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3500TermPos : ∀ x ∈ L3500Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3500Ctx) L3500W_le L3500W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3500Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3500Shape pshapes_len)
    L3500Shape hpos hfoldPS L3500Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3500Bank {x : Fin 6 → ℝ} (hx : x ∈ L3500Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3500TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3501 -/

def L3501Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3501Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3501Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L3501Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3501Cert : NLICert6 := mkRad2Cert L3501Lo L3501Hi L3501Cq L3501Wq

def L3501W : Fin 6 → PInt := rad2W L3501Cert

theorem L3501W_le : ∀ i, (L3501Cert.wq i).toQ ≤ (L3501W i).toQ := rad2W_le _

theorem L3501W_nonneg : ∀ i, 0 ≤ (L3501Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3501Wq i).toQ := by fin_cases i <;> norm_num [L3501Wq, QR.toQ]
  exact h

theorem L3501Shape : L3501Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3501Hlo : ∀ i, ((L3501Lo i).toQ : ℝ) ≤ ((L3501Cq i).toQ : ℝ) := by
  intro i
  have h : (L3501Lo i).toQ ≤ (L3501Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3501Hhi : ∀ i, ((L3501Cq i).toQ : ℝ) ≤ ((L3501Hi i).toQ : ℝ) := by
  intro i
  have h : (L3501Cq i).toQ ≤ (L3501Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3501Hwlo : ∀ i, ((L3501Cq i).toQ : ℝ) - ((L3501Lo i).toQ : ℝ) ≤ ((L3501Wq i).toQ : ℝ) := by
  intro i
  have h : (L3501Cq i).toQ - (L3501Lo i).toQ ≤ (L3501Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3501Hwhi : ∀ i, ((L3501Hi i).toQ : ℝ) - ((L3501Cq i).toQ : ℝ) ≤ ((L3501Wq i).toQ : ℝ) := by
  intro i
  have h : (L3501Hi i).toQ - (L3501Cq i).toQ ≤ (L3501Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3501Ctx : NLCtx L3501Cert :=
  mkCtx L3501Cert L3501Hlo L3501Hhi L3501Hwlo L3501Hwhi

/-- **The packed terminal accepts `L3501`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3501Term : pCheckTerm L3501W L3501Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3501TermPos : ∀ x ∈ L3501Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3501Ctx) L3501W_le L3501W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3501Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3501Shape pshapes_len)
    L3501Shape hpos hfoldPS L3501Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3501Bank {x : Fin 6 → ℝ} (hx : x ∈ L3501Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3501TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3502 -/

def L3502Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3502Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def L3502Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L3502Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3502Cert : NLICert6 := mkRad2Cert L3502Lo L3502Hi L3502Cq L3502Wq

def L3502W : Fin 6 → PInt := rad2W L3502Cert

theorem L3502W_le : ∀ i, (L3502Cert.wq i).toQ ≤ (L3502W i).toQ := rad2W_le _

theorem L3502W_nonneg : ∀ i, 0 ≤ (L3502Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3502Wq i).toQ := by fin_cases i <;> norm_num [L3502Wq, QR.toQ]
  exact h

theorem L3502Shape : L3502Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3502Hlo : ∀ i, ((L3502Lo i).toQ : ℝ) ≤ ((L3502Cq i).toQ : ℝ) := by
  intro i
  have h : (L3502Lo i).toQ ≤ (L3502Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3502Hhi : ∀ i, ((L3502Cq i).toQ : ℝ) ≤ ((L3502Hi i).toQ : ℝ) := by
  intro i
  have h : (L3502Cq i).toQ ≤ (L3502Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3502Hwlo : ∀ i, ((L3502Cq i).toQ : ℝ) - ((L3502Lo i).toQ : ℝ) ≤ ((L3502Wq i).toQ : ℝ) := by
  intro i
  have h : (L3502Cq i).toQ - (L3502Lo i).toQ ≤ (L3502Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3502Hwhi : ∀ i, ((L3502Hi i).toQ : ℝ) - ((L3502Cq i).toQ : ℝ) ≤ ((L3502Wq i).toQ : ℝ) := by
  intro i
  have h : (L3502Hi i).toQ - (L3502Cq i).toQ ≤ (L3502Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3502Ctx : NLCtx L3502Cert :=
  mkCtx L3502Cert L3502Hlo L3502Hhi L3502Hwlo L3502Hwhi

/-- **The packed terminal accepts `L3502`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3502Term : pCheckTerm L3502W L3502Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3502TermPos : ∀ x ∈ L3502Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3502Ctx) L3502W_le L3502W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3502Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3502Shape pshapes_len)
    L3502Shape hpos hfoldPS L3502Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3502Bank {x : Fin 6 → ℝ} (hx : x ∈ L3502Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3502TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3503 -/

def L3503Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3503Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3503Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L3503Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3503Cert : NLICert6 := mkRad2Cert L3503Lo L3503Hi L3503Cq L3503Wq

def L3503W : Fin 6 → PInt := rad2W L3503Cert

theorem L3503W_le : ∀ i, (L3503Cert.wq i).toQ ≤ (L3503W i).toQ := rad2W_le _

theorem L3503W_nonneg : ∀ i, 0 ≤ (L3503Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3503Wq i).toQ := by fin_cases i <;> norm_num [L3503Wq, QR.toQ]
  exact h

theorem L3503Shape : L3503Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3503Hlo : ∀ i, ((L3503Lo i).toQ : ℝ) ≤ ((L3503Cq i).toQ : ℝ) := by
  intro i
  have h : (L3503Lo i).toQ ≤ (L3503Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3503Hhi : ∀ i, ((L3503Cq i).toQ : ℝ) ≤ ((L3503Hi i).toQ : ℝ) := by
  intro i
  have h : (L3503Cq i).toQ ≤ (L3503Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3503Hwlo : ∀ i, ((L3503Cq i).toQ : ℝ) - ((L3503Lo i).toQ : ℝ) ≤ ((L3503Wq i).toQ : ℝ) := by
  intro i
  have h : (L3503Cq i).toQ - (L3503Lo i).toQ ≤ (L3503Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3503Hwhi : ∀ i, ((L3503Hi i).toQ : ℝ) - ((L3503Cq i).toQ : ℝ) ≤ ((L3503Wq i).toQ : ℝ) := by
  intro i
  have h : (L3503Hi i).toQ - (L3503Cq i).toQ ≤ (L3503Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3503Ctx : NLCtx L3503Cert :=
  mkCtx L3503Cert L3503Hlo L3503Hhi L3503Hwlo L3503Hwhi

/-- **The packed terminal accepts `L3503`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3503Term : pCheckTerm L3503W L3503Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3503TermPos : ∀ x ∈ L3503Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3503Ctx) L3503W_le L3503W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3503Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3503Shape pshapes_len)
    L3503Shape hpos hfoldPS L3503Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3503Bank {x : Fin 6 → ℝ} (hx : x ∈ L3503Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3503TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
