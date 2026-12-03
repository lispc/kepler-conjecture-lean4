/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_214 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3424 -/

def L3424Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3424Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3424Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3424Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3424Cert : NLICert6 := mkRad2Cert L3424Lo L3424Hi L3424Cq L3424Wq

def L3424W : Fin 6 → PInt := rad2W L3424Cert

theorem L3424W_le : ∀ i, (L3424Cert.wq i).toQ ≤ (L3424W i).toQ := rad2W_le _

theorem L3424W_nonneg : ∀ i, 0 ≤ (L3424Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3424Wq i).toQ := by fin_cases i <;> norm_num [L3424Wq, QR.toQ]
  exact h

theorem L3424Shape : L3424Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3424Hlo : ∀ i, ((L3424Lo i).toQ : ℝ) ≤ ((L3424Cq i).toQ : ℝ) := by
  intro i
  have h : (L3424Lo i).toQ ≤ (L3424Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3424Hhi : ∀ i, ((L3424Cq i).toQ : ℝ) ≤ ((L3424Hi i).toQ : ℝ) := by
  intro i
  have h : (L3424Cq i).toQ ≤ (L3424Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3424Hwlo : ∀ i, ((L3424Cq i).toQ : ℝ) - ((L3424Lo i).toQ : ℝ) ≤ ((L3424Wq i).toQ : ℝ) := by
  intro i
  have h : (L3424Cq i).toQ - (L3424Lo i).toQ ≤ (L3424Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3424Hwhi : ∀ i, ((L3424Hi i).toQ : ℝ) - ((L3424Cq i).toQ : ℝ) ≤ ((L3424Wq i).toQ : ℝ) := by
  intro i
  have h : (L3424Hi i).toQ - (L3424Cq i).toQ ≤ (L3424Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3424Ctx : NLCtx L3424Cert :=
  mkCtx L3424Cert L3424Hlo L3424Hhi L3424Hwlo L3424Hwhi

/-- **The packed terminal accepts `L3424`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3424Term : pCheckTerm L3424W L3424Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3424TermPos : ∀ x ∈ L3424Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3424Ctx) L3424W_le L3424W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3424Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3424Shape pshapes_len)
    L3424Shape hpos hfoldPS L3424Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3424Bank {x : Fin 6 → ℝ} (hx : x ∈ L3424Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3424TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3425 -/

def L3425Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3425Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3425Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3425Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3425Cert : NLICert6 := mkRad2Cert L3425Lo L3425Hi L3425Cq L3425Wq

def L3425W : Fin 6 → PInt := rad2W L3425Cert

theorem L3425W_le : ∀ i, (L3425Cert.wq i).toQ ≤ (L3425W i).toQ := rad2W_le _

theorem L3425W_nonneg : ∀ i, 0 ≤ (L3425Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3425Wq i).toQ := by fin_cases i <;> norm_num [L3425Wq, QR.toQ]
  exact h

theorem L3425Shape : L3425Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3425Hlo : ∀ i, ((L3425Lo i).toQ : ℝ) ≤ ((L3425Cq i).toQ : ℝ) := by
  intro i
  have h : (L3425Lo i).toQ ≤ (L3425Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3425Hhi : ∀ i, ((L3425Cq i).toQ : ℝ) ≤ ((L3425Hi i).toQ : ℝ) := by
  intro i
  have h : (L3425Cq i).toQ ≤ (L3425Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3425Hwlo : ∀ i, ((L3425Cq i).toQ : ℝ) - ((L3425Lo i).toQ : ℝ) ≤ ((L3425Wq i).toQ : ℝ) := by
  intro i
  have h : (L3425Cq i).toQ - (L3425Lo i).toQ ≤ (L3425Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3425Hwhi : ∀ i, ((L3425Hi i).toQ : ℝ) - ((L3425Cq i).toQ : ℝ) ≤ ((L3425Wq i).toQ : ℝ) := by
  intro i
  have h : (L3425Hi i).toQ - (L3425Cq i).toQ ≤ (L3425Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3425Ctx : NLCtx L3425Cert :=
  mkCtx L3425Cert L3425Hlo L3425Hhi L3425Hwlo L3425Hwhi

/-- **The packed terminal accepts `L3425`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3425Term : pCheckTerm L3425W L3425Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3425TermPos : ∀ x ∈ L3425Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3425Ctx) L3425W_le L3425W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3425Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3425Shape pshapes_len)
    L3425Shape hpos hfoldPS L3425Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3425Bank {x : Fin 6 → ℝ} (hx : x ∈ L3425Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3425TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3426 -/

def L3426Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3426Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3426Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3426Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3426Cert : NLICert6 := mkRad2Cert L3426Lo L3426Hi L3426Cq L3426Wq

def L3426W : Fin 6 → PInt := rad2W L3426Cert

theorem L3426W_le : ∀ i, (L3426Cert.wq i).toQ ≤ (L3426W i).toQ := rad2W_le _

theorem L3426W_nonneg : ∀ i, 0 ≤ (L3426Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3426Wq i).toQ := by fin_cases i <;> norm_num [L3426Wq, QR.toQ]
  exact h

theorem L3426Shape : L3426Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3426Hlo : ∀ i, ((L3426Lo i).toQ : ℝ) ≤ ((L3426Cq i).toQ : ℝ) := by
  intro i
  have h : (L3426Lo i).toQ ≤ (L3426Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3426Hhi : ∀ i, ((L3426Cq i).toQ : ℝ) ≤ ((L3426Hi i).toQ : ℝ) := by
  intro i
  have h : (L3426Cq i).toQ ≤ (L3426Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3426Hwlo : ∀ i, ((L3426Cq i).toQ : ℝ) - ((L3426Lo i).toQ : ℝ) ≤ ((L3426Wq i).toQ : ℝ) := by
  intro i
  have h : (L3426Cq i).toQ - (L3426Lo i).toQ ≤ (L3426Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3426Hwhi : ∀ i, ((L3426Hi i).toQ : ℝ) - ((L3426Cq i).toQ : ℝ) ≤ ((L3426Wq i).toQ : ℝ) := by
  intro i
  have h : (L3426Hi i).toQ - (L3426Cq i).toQ ≤ (L3426Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3426Ctx : NLCtx L3426Cert :=
  mkCtx L3426Cert L3426Hlo L3426Hhi L3426Hwlo L3426Hwhi

/-- **The packed terminal accepts `L3426`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3426Term : pCheckTerm L3426W L3426Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3426TermPos : ∀ x ∈ L3426Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3426Ctx) L3426W_le L3426W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3426Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3426Shape pshapes_len)
    L3426Shape hpos hfoldPS L3426Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3426Bank {x : Fin 6 → ℝ} (hx : x ∈ L3426Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3426TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3427 -/

def L3427Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3427Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3427Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3427Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3427Cert : NLICert6 := mkRad2Cert L3427Lo L3427Hi L3427Cq L3427Wq

def L3427W : Fin 6 → PInt := rad2W L3427Cert

theorem L3427W_le : ∀ i, (L3427Cert.wq i).toQ ≤ (L3427W i).toQ := rad2W_le _

theorem L3427W_nonneg : ∀ i, 0 ≤ (L3427Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3427Wq i).toQ := by fin_cases i <;> norm_num [L3427Wq, QR.toQ]
  exact h

theorem L3427Shape : L3427Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3427Hlo : ∀ i, ((L3427Lo i).toQ : ℝ) ≤ ((L3427Cq i).toQ : ℝ) := by
  intro i
  have h : (L3427Lo i).toQ ≤ (L3427Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3427Hhi : ∀ i, ((L3427Cq i).toQ : ℝ) ≤ ((L3427Hi i).toQ : ℝ) := by
  intro i
  have h : (L3427Cq i).toQ ≤ (L3427Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3427Hwlo : ∀ i, ((L3427Cq i).toQ : ℝ) - ((L3427Lo i).toQ : ℝ) ≤ ((L3427Wq i).toQ : ℝ) := by
  intro i
  have h : (L3427Cq i).toQ - (L3427Lo i).toQ ≤ (L3427Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3427Hwhi : ∀ i, ((L3427Hi i).toQ : ℝ) - ((L3427Cq i).toQ : ℝ) ≤ ((L3427Wq i).toQ : ℝ) := by
  intro i
  have h : (L3427Hi i).toQ - (L3427Cq i).toQ ≤ (L3427Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3427Ctx : NLCtx L3427Cert :=
  mkCtx L3427Cert L3427Hlo L3427Hhi L3427Hwlo L3427Hwhi

/-- **The packed terminal accepts `L3427`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3427Term : pCheckTerm L3427W L3427Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3427TermPos : ∀ x ∈ L3427Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3427Ctx) L3427W_le L3427W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3427Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3427Shape pshapes_len)
    L3427Shape hpos hfoldPS L3427Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3427Bank {x : Fin 6 → ℝ} (hx : x ∈ L3427Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3427TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3428 -/

def L3428Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3428Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3428Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3428Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3428Cert : NLICert6 := mkRad2Cert L3428Lo L3428Hi L3428Cq L3428Wq

def L3428W : Fin 6 → PInt := rad2W L3428Cert

theorem L3428W_le : ∀ i, (L3428Cert.wq i).toQ ≤ (L3428W i).toQ := rad2W_le _

theorem L3428W_nonneg : ∀ i, 0 ≤ (L3428Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3428Wq i).toQ := by fin_cases i <;> norm_num [L3428Wq, QR.toQ]
  exact h

theorem L3428Shape : L3428Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3428Hlo : ∀ i, ((L3428Lo i).toQ : ℝ) ≤ ((L3428Cq i).toQ : ℝ) := by
  intro i
  have h : (L3428Lo i).toQ ≤ (L3428Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3428Hhi : ∀ i, ((L3428Cq i).toQ : ℝ) ≤ ((L3428Hi i).toQ : ℝ) := by
  intro i
  have h : (L3428Cq i).toQ ≤ (L3428Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3428Hwlo : ∀ i, ((L3428Cq i).toQ : ℝ) - ((L3428Lo i).toQ : ℝ) ≤ ((L3428Wq i).toQ : ℝ) := by
  intro i
  have h : (L3428Cq i).toQ - (L3428Lo i).toQ ≤ (L3428Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3428Hwhi : ∀ i, ((L3428Hi i).toQ : ℝ) - ((L3428Cq i).toQ : ℝ) ≤ ((L3428Wq i).toQ : ℝ) := by
  intro i
  have h : (L3428Hi i).toQ - (L3428Cq i).toQ ≤ (L3428Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3428Ctx : NLCtx L3428Cert :=
  mkCtx L3428Cert L3428Hlo L3428Hhi L3428Hwlo L3428Hwhi

/-- **The packed terminal accepts `L3428`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3428Term : pCheckTerm L3428W L3428Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3428TermPos : ∀ x ∈ L3428Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3428Ctx) L3428W_le L3428W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3428Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3428Shape pshapes_len)
    L3428Shape hpos hfoldPS L3428Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3428Bank {x : Fin 6 → ℝ} (hx : x ∈ L3428Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3428TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3429 -/

def L3429Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3429Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3429Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3429Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3429Cert : NLICert6 := mkRad2Cert L3429Lo L3429Hi L3429Cq L3429Wq

def L3429W : Fin 6 → PInt := rad2W L3429Cert

theorem L3429W_le : ∀ i, (L3429Cert.wq i).toQ ≤ (L3429W i).toQ := rad2W_le _

theorem L3429W_nonneg : ∀ i, 0 ≤ (L3429Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3429Wq i).toQ := by fin_cases i <;> norm_num [L3429Wq, QR.toQ]
  exact h

theorem L3429Shape : L3429Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3429Hlo : ∀ i, ((L3429Lo i).toQ : ℝ) ≤ ((L3429Cq i).toQ : ℝ) := by
  intro i
  have h : (L3429Lo i).toQ ≤ (L3429Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3429Hhi : ∀ i, ((L3429Cq i).toQ : ℝ) ≤ ((L3429Hi i).toQ : ℝ) := by
  intro i
  have h : (L3429Cq i).toQ ≤ (L3429Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3429Hwlo : ∀ i, ((L3429Cq i).toQ : ℝ) - ((L3429Lo i).toQ : ℝ) ≤ ((L3429Wq i).toQ : ℝ) := by
  intro i
  have h : (L3429Cq i).toQ - (L3429Lo i).toQ ≤ (L3429Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3429Hwhi : ∀ i, ((L3429Hi i).toQ : ℝ) - ((L3429Cq i).toQ : ℝ) ≤ ((L3429Wq i).toQ : ℝ) := by
  intro i
  have h : (L3429Hi i).toQ - (L3429Cq i).toQ ≤ (L3429Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3429Ctx : NLCtx L3429Cert :=
  mkCtx L3429Cert L3429Hlo L3429Hhi L3429Hwlo L3429Hwhi

/-- **The packed terminal accepts `L3429`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3429Term : pCheckTerm L3429W L3429Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3429TermPos : ∀ x ∈ L3429Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3429Ctx) L3429W_le L3429W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3429Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3429Shape pshapes_len)
    L3429Shape hpos hfoldPS L3429Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3429Bank {x : Fin 6 → ℝ} (hx : x ∈ L3429Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3429TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3430 -/

def L3430Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3430Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3430Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3430Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3430Cert : NLICert6 := mkRad2Cert L3430Lo L3430Hi L3430Cq L3430Wq

def L3430W : Fin 6 → PInt := rad2W L3430Cert

theorem L3430W_le : ∀ i, (L3430Cert.wq i).toQ ≤ (L3430W i).toQ := rad2W_le _

theorem L3430W_nonneg : ∀ i, 0 ≤ (L3430Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3430Wq i).toQ := by fin_cases i <;> norm_num [L3430Wq, QR.toQ]
  exact h

theorem L3430Shape : L3430Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3430Hlo : ∀ i, ((L3430Lo i).toQ : ℝ) ≤ ((L3430Cq i).toQ : ℝ) := by
  intro i
  have h : (L3430Lo i).toQ ≤ (L3430Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3430Hhi : ∀ i, ((L3430Cq i).toQ : ℝ) ≤ ((L3430Hi i).toQ : ℝ) := by
  intro i
  have h : (L3430Cq i).toQ ≤ (L3430Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3430Hwlo : ∀ i, ((L3430Cq i).toQ : ℝ) - ((L3430Lo i).toQ : ℝ) ≤ ((L3430Wq i).toQ : ℝ) := by
  intro i
  have h : (L3430Cq i).toQ - (L3430Lo i).toQ ≤ (L3430Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3430Hwhi : ∀ i, ((L3430Hi i).toQ : ℝ) - ((L3430Cq i).toQ : ℝ) ≤ ((L3430Wq i).toQ : ℝ) := by
  intro i
  have h : (L3430Hi i).toQ - (L3430Cq i).toQ ≤ (L3430Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3430Ctx : NLCtx L3430Cert :=
  mkCtx L3430Cert L3430Hlo L3430Hhi L3430Hwlo L3430Hwhi

/-- **The packed terminal accepts `L3430`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3430Term : pCheckTerm L3430W L3430Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3430TermPos : ∀ x ∈ L3430Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3430Ctx) L3430W_le L3430W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3430Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3430Shape pshapes_len)
    L3430Shape hpos hfoldPS L3430Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3430Bank {x : Fin 6 → ℝ} (hx : x ∈ L3430Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3430TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3431 -/

def L3431Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3431Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3431Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3431Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3431Cert : NLICert6 := mkRad2Cert L3431Lo L3431Hi L3431Cq L3431Wq

def L3431W : Fin 6 → PInt := rad2W L3431Cert

theorem L3431W_le : ∀ i, (L3431Cert.wq i).toQ ≤ (L3431W i).toQ := rad2W_le _

theorem L3431W_nonneg : ∀ i, 0 ≤ (L3431Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3431Wq i).toQ := by fin_cases i <;> norm_num [L3431Wq, QR.toQ]
  exact h

theorem L3431Shape : L3431Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3431Hlo : ∀ i, ((L3431Lo i).toQ : ℝ) ≤ ((L3431Cq i).toQ : ℝ) := by
  intro i
  have h : (L3431Lo i).toQ ≤ (L3431Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3431Hhi : ∀ i, ((L3431Cq i).toQ : ℝ) ≤ ((L3431Hi i).toQ : ℝ) := by
  intro i
  have h : (L3431Cq i).toQ ≤ (L3431Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3431Hwlo : ∀ i, ((L3431Cq i).toQ : ℝ) - ((L3431Lo i).toQ : ℝ) ≤ ((L3431Wq i).toQ : ℝ) := by
  intro i
  have h : (L3431Cq i).toQ - (L3431Lo i).toQ ≤ (L3431Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3431Hwhi : ∀ i, ((L3431Hi i).toQ : ℝ) - ((L3431Cq i).toQ : ℝ) ≤ ((L3431Wq i).toQ : ℝ) := by
  intro i
  have h : (L3431Hi i).toQ - (L3431Cq i).toQ ≤ (L3431Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3431Ctx : NLCtx L3431Cert :=
  mkCtx L3431Cert L3431Hlo L3431Hhi L3431Hwlo L3431Hwhi

/-- **The packed terminal accepts `L3431`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3431Term : pCheckTerm L3431W L3431Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3431TermPos : ∀ x ∈ L3431Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3431Ctx) L3431W_le L3431W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3431Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3431Shape pshapes_len)
    L3431Shape hpos hfoldPS L3431Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3431Bank {x : Fin 6 → ℝ} (hx : x ∈ L3431Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3431TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3432 -/

def L3432Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3432Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3432Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3432Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3432Cert : NLICert6 := mkRad2Cert L3432Lo L3432Hi L3432Cq L3432Wq

def L3432W : Fin 6 → PInt := rad2W L3432Cert

theorem L3432W_le : ∀ i, (L3432Cert.wq i).toQ ≤ (L3432W i).toQ := rad2W_le _

theorem L3432W_nonneg : ∀ i, 0 ≤ (L3432Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3432Wq i).toQ := by fin_cases i <;> norm_num [L3432Wq, QR.toQ]
  exact h

theorem L3432Shape : L3432Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3432Hlo : ∀ i, ((L3432Lo i).toQ : ℝ) ≤ ((L3432Cq i).toQ : ℝ) := by
  intro i
  have h : (L3432Lo i).toQ ≤ (L3432Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3432Hhi : ∀ i, ((L3432Cq i).toQ : ℝ) ≤ ((L3432Hi i).toQ : ℝ) := by
  intro i
  have h : (L3432Cq i).toQ ≤ (L3432Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3432Hwlo : ∀ i, ((L3432Cq i).toQ : ℝ) - ((L3432Lo i).toQ : ℝ) ≤ ((L3432Wq i).toQ : ℝ) := by
  intro i
  have h : (L3432Cq i).toQ - (L3432Lo i).toQ ≤ (L3432Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3432Hwhi : ∀ i, ((L3432Hi i).toQ : ℝ) - ((L3432Cq i).toQ : ℝ) ≤ ((L3432Wq i).toQ : ℝ) := by
  intro i
  have h : (L3432Hi i).toQ - (L3432Cq i).toQ ≤ (L3432Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3432Ctx : NLCtx L3432Cert :=
  mkCtx L3432Cert L3432Hlo L3432Hhi L3432Hwlo L3432Hwhi

/-- **The packed terminal accepts `L3432`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3432Term : pCheckTerm L3432W L3432Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3432TermPos : ∀ x ∈ L3432Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3432Ctx) L3432W_le L3432W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3432Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3432Shape pshapes_len)
    L3432Shape hpos hfoldPS L3432Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3432Bank {x : Fin 6 → ℝ} (hx : x ∈ L3432Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3432TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3433 -/

def L3433Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3433Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3433Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3433Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3433Cert : NLICert6 := mkRad2Cert L3433Lo L3433Hi L3433Cq L3433Wq

def L3433W : Fin 6 → PInt := rad2W L3433Cert

theorem L3433W_le : ∀ i, (L3433Cert.wq i).toQ ≤ (L3433W i).toQ := rad2W_le _

theorem L3433W_nonneg : ∀ i, 0 ≤ (L3433Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3433Wq i).toQ := by fin_cases i <;> norm_num [L3433Wq, QR.toQ]
  exact h

theorem L3433Shape : L3433Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3433Hlo : ∀ i, ((L3433Lo i).toQ : ℝ) ≤ ((L3433Cq i).toQ : ℝ) := by
  intro i
  have h : (L3433Lo i).toQ ≤ (L3433Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3433Hhi : ∀ i, ((L3433Cq i).toQ : ℝ) ≤ ((L3433Hi i).toQ : ℝ) := by
  intro i
  have h : (L3433Cq i).toQ ≤ (L3433Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3433Hwlo : ∀ i, ((L3433Cq i).toQ : ℝ) - ((L3433Lo i).toQ : ℝ) ≤ ((L3433Wq i).toQ : ℝ) := by
  intro i
  have h : (L3433Cq i).toQ - (L3433Lo i).toQ ≤ (L3433Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3433Hwhi : ∀ i, ((L3433Hi i).toQ : ℝ) - ((L3433Cq i).toQ : ℝ) ≤ ((L3433Wq i).toQ : ℝ) := by
  intro i
  have h : (L3433Hi i).toQ - (L3433Cq i).toQ ≤ (L3433Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3433Ctx : NLCtx L3433Cert :=
  mkCtx L3433Cert L3433Hlo L3433Hhi L3433Hwlo L3433Hwhi

/-- **The packed terminal accepts `L3433`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3433Term : pCheckTerm L3433W L3433Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3433TermPos : ∀ x ∈ L3433Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3433Ctx) L3433W_le L3433W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3433Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3433Shape pshapes_len)
    L3433Shape hpos hfoldPS L3433Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3433Bank {x : Fin 6 → ℝ} (hx : x ∈ L3433Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3433TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3434 -/

def L3434Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3434Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3434Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3434Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3434Cert : NLICert6 := mkRad2Cert L3434Lo L3434Hi L3434Cq L3434Wq

def L3434W : Fin 6 → PInt := rad2W L3434Cert

theorem L3434W_le : ∀ i, (L3434Cert.wq i).toQ ≤ (L3434W i).toQ := rad2W_le _

theorem L3434W_nonneg : ∀ i, 0 ≤ (L3434Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3434Wq i).toQ := by fin_cases i <;> norm_num [L3434Wq, QR.toQ]
  exact h

theorem L3434Shape : L3434Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3434Hlo : ∀ i, ((L3434Lo i).toQ : ℝ) ≤ ((L3434Cq i).toQ : ℝ) := by
  intro i
  have h : (L3434Lo i).toQ ≤ (L3434Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3434Hhi : ∀ i, ((L3434Cq i).toQ : ℝ) ≤ ((L3434Hi i).toQ : ℝ) := by
  intro i
  have h : (L3434Cq i).toQ ≤ (L3434Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3434Hwlo : ∀ i, ((L3434Cq i).toQ : ℝ) - ((L3434Lo i).toQ : ℝ) ≤ ((L3434Wq i).toQ : ℝ) := by
  intro i
  have h : (L3434Cq i).toQ - (L3434Lo i).toQ ≤ (L3434Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3434Hwhi : ∀ i, ((L3434Hi i).toQ : ℝ) - ((L3434Cq i).toQ : ℝ) ≤ ((L3434Wq i).toQ : ℝ) := by
  intro i
  have h : (L3434Hi i).toQ - (L3434Cq i).toQ ≤ (L3434Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3434Ctx : NLCtx L3434Cert :=
  mkCtx L3434Cert L3434Hlo L3434Hhi L3434Hwlo L3434Hwhi

/-- **The packed terminal accepts `L3434`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3434Term : pCheckTerm L3434W L3434Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3434TermPos : ∀ x ∈ L3434Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3434Ctx) L3434W_le L3434W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3434Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3434Shape pshapes_len)
    L3434Shape hpos hfoldPS L3434Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3434Bank {x : Fin 6 → ℝ} (hx : x ∈ L3434Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3434TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3435 -/

def L3435Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3435Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3435Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3435Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3435Cert : NLICert6 := mkRad2Cert L3435Lo L3435Hi L3435Cq L3435Wq

def L3435W : Fin 6 → PInt := rad2W L3435Cert

theorem L3435W_le : ∀ i, (L3435Cert.wq i).toQ ≤ (L3435W i).toQ := rad2W_le _

theorem L3435W_nonneg : ∀ i, 0 ≤ (L3435Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3435Wq i).toQ := by fin_cases i <;> norm_num [L3435Wq, QR.toQ]
  exact h

theorem L3435Shape : L3435Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3435Hlo : ∀ i, ((L3435Lo i).toQ : ℝ) ≤ ((L3435Cq i).toQ : ℝ) := by
  intro i
  have h : (L3435Lo i).toQ ≤ (L3435Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3435Hhi : ∀ i, ((L3435Cq i).toQ : ℝ) ≤ ((L3435Hi i).toQ : ℝ) := by
  intro i
  have h : (L3435Cq i).toQ ≤ (L3435Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3435Hwlo : ∀ i, ((L3435Cq i).toQ : ℝ) - ((L3435Lo i).toQ : ℝ) ≤ ((L3435Wq i).toQ : ℝ) := by
  intro i
  have h : (L3435Cq i).toQ - (L3435Lo i).toQ ≤ (L3435Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3435Hwhi : ∀ i, ((L3435Hi i).toQ : ℝ) - ((L3435Cq i).toQ : ℝ) ≤ ((L3435Wq i).toQ : ℝ) := by
  intro i
  have h : (L3435Hi i).toQ - (L3435Cq i).toQ ≤ (L3435Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3435Ctx : NLCtx L3435Cert :=
  mkCtx L3435Cert L3435Hlo L3435Hhi L3435Hwlo L3435Hwhi

/-- **The packed terminal accepts `L3435`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3435Term : pCheckTerm L3435W L3435Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3435TermPos : ∀ x ∈ L3435Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3435Ctx) L3435W_le L3435W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3435Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3435Shape pshapes_len)
    L3435Shape hpos hfoldPS L3435Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3435Bank {x : Fin 6 → ℝ} (hx : x ∈ L3435Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3435TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3436 -/

def L3436Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3436Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3436Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3436Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3436Cert : NLICert6 := mkRad2Cert L3436Lo L3436Hi L3436Cq L3436Wq

def L3436W : Fin 6 → PInt := rad2W L3436Cert

theorem L3436W_le : ∀ i, (L3436Cert.wq i).toQ ≤ (L3436W i).toQ := rad2W_le _

theorem L3436W_nonneg : ∀ i, 0 ≤ (L3436Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3436Wq i).toQ := by fin_cases i <;> norm_num [L3436Wq, QR.toQ]
  exact h

theorem L3436Shape : L3436Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3436Hlo : ∀ i, ((L3436Lo i).toQ : ℝ) ≤ ((L3436Cq i).toQ : ℝ) := by
  intro i
  have h : (L3436Lo i).toQ ≤ (L3436Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3436Hhi : ∀ i, ((L3436Cq i).toQ : ℝ) ≤ ((L3436Hi i).toQ : ℝ) := by
  intro i
  have h : (L3436Cq i).toQ ≤ (L3436Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3436Hwlo : ∀ i, ((L3436Cq i).toQ : ℝ) - ((L3436Lo i).toQ : ℝ) ≤ ((L3436Wq i).toQ : ℝ) := by
  intro i
  have h : (L3436Cq i).toQ - (L3436Lo i).toQ ≤ (L3436Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3436Hwhi : ∀ i, ((L3436Hi i).toQ : ℝ) - ((L3436Cq i).toQ : ℝ) ≤ ((L3436Wq i).toQ : ℝ) := by
  intro i
  have h : (L3436Hi i).toQ - (L3436Cq i).toQ ≤ (L3436Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3436Ctx : NLCtx L3436Cert :=
  mkCtx L3436Cert L3436Hlo L3436Hhi L3436Hwlo L3436Hwhi

/-- **The packed terminal accepts `L3436`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3436Term : pCheckTerm L3436W L3436Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3436TermPos : ∀ x ∈ L3436Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3436Ctx) L3436W_le L3436W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3436Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3436Shape pshapes_len)
    L3436Shape hpos hfoldPS L3436Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3436Bank {x : Fin 6 → ℝ} (hx : x ∈ L3436Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3436TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3437 -/

def L3437Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3437Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3437Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3437Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3437Cert : NLICert6 := mkRad2Cert L3437Lo L3437Hi L3437Cq L3437Wq

def L3437W : Fin 6 → PInt := rad2W L3437Cert

theorem L3437W_le : ∀ i, (L3437Cert.wq i).toQ ≤ (L3437W i).toQ := rad2W_le _

theorem L3437W_nonneg : ∀ i, 0 ≤ (L3437Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3437Wq i).toQ := by fin_cases i <;> norm_num [L3437Wq, QR.toQ]
  exact h

theorem L3437Shape : L3437Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3437Hlo : ∀ i, ((L3437Lo i).toQ : ℝ) ≤ ((L3437Cq i).toQ : ℝ) := by
  intro i
  have h : (L3437Lo i).toQ ≤ (L3437Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3437Hhi : ∀ i, ((L3437Cq i).toQ : ℝ) ≤ ((L3437Hi i).toQ : ℝ) := by
  intro i
  have h : (L3437Cq i).toQ ≤ (L3437Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3437Hwlo : ∀ i, ((L3437Cq i).toQ : ℝ) - ((L3437Lo i).toQ : ℝ) ≤ ((L3437Wq i).toQ : ℝ) := by
  intro i
  have h : (L3437Cq i).toQ - (L3437Lo i).toQ ≤ (L3437Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3437Hwhi : ∀ i, ((L3437Hi i).toQ : ℝ) - ((L3437Cq i).toQ : ℝ) ≤ ((L3437Wq i).toQ : ℝ) := by
  intro i
  have h : (L3437Hi i).toQ - (L3437Cq i).toQ ≤ (L3437Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3437Ctx : NLCtx L3437Cert :=
  mkCtx L3437Cert L3437Hlo L3437Hhi L3437Hwlo L3437Hwhi

/-- **The packed terminal accepts `L3437`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3437Term : pCheckTerm L3437W L3437Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3437TermPos : ∀ x ∈ L3437Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3437Ctx) L3437W_le L3437W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3437Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3437Shape pshapes_len)
    L3437Shape hpos hfoldPS L3437Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3437Bank {x : Fin 6 → ℝ} (hx : x ∈ L3437Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3437TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3438 -/

def L3438Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3438Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3438Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3438Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3438Cert : NLICert6 := mkRad2Cert L3438Lo L3438Hi L3438Cq L3438Wq

def L3438W : Fin 6 → PInt := rad2W L3438Cert

theorem L3438W_le : ∀ i, (L3438Cert.wq i).toQ ≤ (L3438W i).toQ := rad2W_le _

theorem L3438W_nonneg : ∀ i, 0 ≤ (L3438Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3438Wq i).toQ := by fin_cases i <;> norm_num [L3438Wq, QR.toQ]
  exact h

theorem L3438Shape : L3438Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3438Hlo : ∀ i, ((L3438Lo i).toQ : ℝ) ≤ ((L3438Cq i).toQ : ℝ) := by
  intro i
  have h : (L3438Lo i).toQ ≤ (L3438Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3438Hhi : ∀ i, ((L3438Cq i).toQ : ℝ) ≤ ((L3438Hi i).toQ : ℝ) := by
  intro i
  have h : (L3438Cq i).toQ ≤ (L3438Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3438Hwlo : ∀ i, ((L3438Cq i).toQ : ℝ) - ((L3438Lo i).toQ : ℝ) ≤ ((L3438Wq i).toQ : ℝ) := by
  intro i
  have h : (L3438Cq i).toQ - (L3438Lo i).toQ ≤ (L3438Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3438Hwhi : ∀ i, ((L3438Hi i).toQ : ℝ) - ((L3438Cq i).toQ : ℝ) ≤ ((L3438Wq i).toQ : ℝ) := by
  intro i
  have h : (L3438Hi i).toQ - (L3438Cq i).toQ ≤ (L3438Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3438Ctx : NLCtx L3438Cert :=
  mkCtx L3438Cert L3438Hlo L3438Hhi L3438Hwlo L3438Hwhi

/-- **The packed terminal accepts `L3438`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3438Term : pCheckTerm L3438W L3438Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3438TermPos : ∀ x ∈ L3438Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3438Ctx) L3438W_le L3438W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3438Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3438Shape pshapes_len)
    L3438Shape hpos hfoldPS L3438Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3438Bank {x : Fin 6 → ℝ} (hx : x ∈ L3438Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3438TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3439 -/

def L3439Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3439Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3439Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3439Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3439Cert : NLICert6 := mkRad2Cert L3439Lo L3439Hi L3439Cq L3439Wq

def L3439W : Fin 6 → PInt := rad2W L3439Cert

theorem L3439W_le : ∀ i, (L3439Cert.wq i).toQ ≤ (L3439W i).toQ := rad2W_le _

theorem L3439W_nonneg : ∀ i, 0 ≤ (L3439Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3439Wq i).toQ := by fin_cases i <;> norm_num [L3439Wq, QR.toQ]
  exact h

theorem L3439Shape : L3439Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3439Hlo : ∀ i, ((L3439Lo i).toQ : ℝ) ≤ ((L3439Cq i).toQ : ℝ) := by
  intro i
  have h : (L3439Lo i).toQ ≤ (L3439Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3439Hhi : ∀ i, ((L3439Cq i).toQ : ℝ) ≤ ((L3439Hi i).toQ : ℝ) := by
  intro i
  have h : (L3439Cq i).toQ ≤ (L3439Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3439Hwlo : ∀ i, ((L3439Cq i).toQ : ℝ) - ((L3439Lo i).toQ : ℝ) ≤ ((L3439Wq i).toQ : ℝ) := by
  intro i
  have h : (L3439Cq i).toQ - (L3439Lo i).toQ ≤ (L3439Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3439Hwhi : ∀ i, ((L3439Hi i).toQ : ℝ) - ((L3439Cq i).toQ : ℝ) ≤ ((L3439Wq i).toQ : ℝ) := by
  intro i
  have h : (L3439Hi i).toQ - (L3439Cq i).toQ ≤ (L3439Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3439Ctx : NLCtx L3439Cert :=
  mkCtx L3439Cert L3439Hlo L3439Hhi L3439Hwlo L3439Hwhi

/-- **The packed terminal accepts `L3439`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3439Term : pCheckTerm L3439W L3439Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3439TermPos : ∀ x ∈ L3439Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3439Ctx) L3439W_le L3439W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3439Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3439Shape pshapes_len)
    L3439Shape hpos hfoldPS L3439Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3439Bank {x : Fin 6 → ℝ} (hx : x ∈ L3439Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3439TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
