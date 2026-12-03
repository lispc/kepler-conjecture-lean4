/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_089 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1424 -/

def L1424Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1424Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1424Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1424Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1424Cert : NLICert6 := mkRad2Cert L1424Lo L1424Hi L1424Cq L1424Wq

def L1424W : Fin 6 → PInt := rad2W L1424Cert

theorem L1424W_le : ∀ i, (L1424Cert.wq i).toQ ≤ (L1424W i).toQ := rad2W_le _

theorem L1424W_nonneg : ∀ i, 0 ≤ (L1424Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1424Wq i).toQ := by fin_cases i <;> norm_num [L1424Wq, QR.toQ]
  exact h

theorem L1424Shape : L1424Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1424Hlo : ∀ i, ((L1424Lo i).toQ : ℝ) ≤ ((L1424Cq i).toQ : ℝ) := by
  intro i
  have h : (L1424Lo i).toQ ≤ (L1424Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1424Hhi : ∀ i, ((L1424Cq i).toQ : ℝ) ≤ ((L1424Hi i).toQ : ℝ) := by
  intro i
  have h : (L1424Cq i).toQ ≤ (L1424Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1424Hwlo : ∀ i, ((L1424Cq i).toQ : ℝ) - ((L1424Lo i).toQ : ℝ) ≤ ((L1424Wq i).toQ : ℝ) := by
  intro i
  have h : (L1424Cq i).toQ - (L1424Lo i).toQ ≤ (L1424Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1424Hwhi : ∀ i, ((L1424Hi i).toQ : ℝ) - ((L1424Cq i).toQ : ℝ) ≤ ((L1424Wq i).toQ : ℝ) := by
  intro i
  have h : (L1424Hi i).toQ - (L1424Cq i).toQ ≤ (L1424Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1424Ctx : NLCtx L1424Cert :=
  mkCtx L1424Cert L1424Hlo L1424Hhi L1424Hwlo L1424Hwhi

/-- **The packed terminal accepts `L1424`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1424Term : pCheckTerm L1424W L1424Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1424TermPos : ∀ x ∈ L1424Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1424Ctx) L1424W_le L1424W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1424Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1424Shape pshapes_len)
    L1424Shape hpos hfoldPS L1424Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1424Bank {x : Fin 6 → ℝ} (hx : x ∈ L1424Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1424TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1425 -/

def L1425Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1425Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1425Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1425Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1425Cert : NLICert6 := mkRad2Cert L1425Lo L1425Hi L1425Cq L1425Wq

def L1425W : Fin 6 → PInt := rad2W L1425Cert

theorem L1425W_le : ∀ i, (L1425Cert.wq i).toQ ≤ (L1425W i).toQ := rad2W_le _

theorem L1425W_nonneg : ∀ i, 0 ≤ (L1425Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1425Wq i).toQ := by fin_cases i <;> norm_num [L1425Wq, QR.toQ]
  exact h

theorem L1425Shape : L1425Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1425Hlo : ∀ i, ((L1425Lo i).toQ : ℝ) ≤ ((L1425Cq i).toQ : ℝ) := by
  intro i
  have h : (L1425Lo i).toQ ≤ (L1425Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1425Hhi : ∀ i, ((L1425Cq i).toQ : ℝ) ≤ ((L1425Hi i).toQ : ℝ) := by
  intro i
  have h : (L1425Cq i).toQ ≤ (L1425Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1425Hwlo : ∀ i, ((L1425Cq i).toQ : ℝ) - ((L1425Lo i).toQ : ℝ) ≤ ((L1425Wq i).toQ : ℝ) := by
  intro i
  have h : (L1425Cq i).toQ - (L1425Lo i).toQ ≤ (L1425Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1425Hwhi : ∀ i, ((L1425Hi i).toQ : ℝ) - ((L1425Cq i).toQ : ℝ) ≤ ((L1425Wq i).toQ : ℝ) := by
  intro i
  have h : (L1425Hi i).toQ - (L1425Cq i).toQ ≤ (L1425Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1425Ctx : NLCtx L1425Cert :=
  mkCtx L1425Cert L1425Hlo L1425Hhi L1425Hwlo L1425Hwhi

/-- **The packed terminal accepts `L1425`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1425Term : pCheckTerm L1425W L1425Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1425TermPos : ∀ x ∈ L1425Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1425Ctx) L1425W_le L1425W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1425Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1425Shape pshapes_len)
    L1425Shape hpos hfoldPS L1425Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1425Bank {x : Fin 6 → ℝ} (hx : x ∈ L1425Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1425TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1426 -/

def L1426Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1426Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1426Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1426Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1426Cert : NLICert6 := mkRad2Cert L1426Lo L1426Hi L1426Cq L1426Wq

def L1426W : Fin 6 → PInt := rad2W L1426Cert

theorem L1426W_le : ∀ i, (L1426Cert.wq i).toQ ≤ (L1426W i).toQ := rad2W_le _

theorem L1426W_nonneg : ∀ i, 0 ≤ (L1426Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1426Wq i).toQ := by fin_cases i <;> norm_num [L1426Wq, QR.toQ]
  exact h

theorem L1426Shape : L1426Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1426Hlo : ∀ i, ((L1426Lo i).toQ : ℝ) ≤ ((L1426Cq i).toQ : ℝ) := by
  intro i
  have h : (L1426Lo i).toQ ≤ (L1426Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1426Hhi : ∀ i, ((L1426Cq i).toQ : ℝ) ≤ ((L1426Hi i).toQ : ℝ) := by
  intro i
  have h : (L1426Cq i).toQ ≤ (L1426Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1426Hwlo : ∀ i, ((L1426Cq i).toQ : ℝ) - ((L1426Lo i).toQ : ℝ) ≤ ((L1426Wq i).toQ : ℝ) := by
  intro i
  have h : (L1426Cq i).toQ - (L1426Lo i).toQ ≤ (L1426Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1426Hwhi : ∀ i, ((L1426Hi i).toQ : ℝ) - ((L1426Cq i).toQ : ℝ) ≤ ((L1426Wq i).toQ : ℝ) := by
  intro i
  have h : (L1426Hi i).toQ - (L1426Cq i).toQ ≤ (L1426Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1426Ctx : NLCtx L1426Cert :=
  mkCtx L1426Cert L1426Hlo L1426Hhi L1426Hwlo L1426Hwhi

/-- **The packed terminal accepts `L1426`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1426Term : pCheckTerm L1426W L1426Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1426TermPos : ∀ x ∈ L1426Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1426Ctx) L1426W_le L1426W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1426Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1426Shape pshapes_len)
    L1426Shape hpos hfoldPS L1426Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1426Bank {x : Fin 6 → ℝ} (hx : x ∈ L1426Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1426TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1427 -/

def L1427Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1427Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1427Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1427Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1427Cert : NLICert6 := mkRad2Cert L1427Lo L1427Hi L1427Cq L1427Wq

def L1427W : Fin 6 → PInt := rad2W L1427Cert

theorem L1427W_le : ∀ i, (L1427Cert.wq i).toQ ≤ (L1427W i).toQ := rad2W_le _

theorem L1427W_nonneg : ∀ i, 0 ≤ (L1427Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1427Wq i).toQ := by fin_cases i <;> norm_num [L1427Wq, QR.toQ]
  exact h

theorem L1427Shape : L1427Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1427Hlo : ∀ i, ((L1427Lo i).toQ : ℝ) ≤ ((L1427Cq i).toQ : ℝ) := by
  intro i
  have h : (L1427Lo i).toQ ≤ (L1427Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1427Hhi : ∀ i, ((L1427Cq i).toQ : ℝ) ≤ ((L1427Hi i).toQ : ℝ) := by
  intro i
  have h : (L1427Cq i).toQ ≤ (L1427Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1427Hwlo : ∀ i, ((L1427Cq i).toQ : ℝ) - ((L1427Lo i).toQ : ℝ) ≤ ((L1427Wq i).toQ : ℝ) := by
  intro i
  have h : (L1427Cq i).toQ - (L1427Lo i).toQ ≤ (L1427Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1427Hwhi : ∀ i, ((L1427Hi i).toQ : ℝ) - ((L1427Cq i).toQ : ℝ) ≤ ((L1427Wq i).toQ : ℝ) := by
  intro i
  have h : (L1427Hi i).toQ - (L1427Cq i).toQ ≤ (L1427Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1427Ctx : NLCtx L1427Cert :=
  mkCtx L1427Cert L1427Hlo L1427Hhi L1427Hwlo L1427Hwhi

/-- **The packed terminal accepts `L1427`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1427Term : pCheckTerm L1427W L1427Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1427TermPos : ∀ x ∈ L1427Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1427Ctx) L1427W_le L1427W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1427Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1427Shape pshapes_len)
    L1427Shape hpos hfoldPS L1427Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1427Bank {x : Fin 6 → ℝ} (hx : x ∈ L1427Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1427TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1428 -/

def L1428Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1428Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1428Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1428Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1428Cert : NLICert6 := mkRad2Cert L1428Lo L1428Hi L1428Cq L1428Wq

def L1428W : Fin 6 → PInt := rad2W L1428Cert

theorem L1428W_le : ∀ i, (L1428Cert.wq i).toQ ≤ (L1428W i).toQ := rad2W_le _

theorem L1428W_nonneg : ∀ i, 0 ≤ (L1428Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1428Wq i).toQ := by fin_cases i <;> norm_num [L1428Wq, QR.toQ]
  exact h

theorem L1428Shape : L1428Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1428Hlo : ∀ i, ((L1428Lo i).toQ : ℝ) ≤ ((L1428Cq i).toQ : ℝ) := by
  intro i
  have h : (L1428Lo i).toQ ≤ (L1428Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1428Hhi : ∀ i, ((L1428Cq i).toQ : ℝ) ≤ ((L1428Hi i).toQ : ℝ) := by
  intro i
  have h : (L1428Cq i).toQ ≤ (L1428Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1428Hwlo : ∀ i, ((L1428Cq i).toQ : ℝ) - ((L1428Lo i).toQ : ℝ) ≤ ((L1428Wq i).toQ : ℝ) := by
  intro i
  have h : (L1428Cq i).toQ - (L1428Lo i).toQ ≤ (L1428Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1428Hwhi : ∀ i, ((L1428Hi i).toQ : ℝ) - ((L1428Cq i).toQ : ℝ) ≤ ((L1428Wq i).toQ : ℝ) := by
  intro i
  have h : (L1428Hi i).toQ - (L1428Cq i).toQ ≤ (L1428Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1428Ctx : NLCtx L1428Cert :=
  mkCtx L1428Cert L1428Hlo L1428Hhi L1428Hwlo L1428Hwhi

/-- **The packed terminal accepts `L1428`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1428Term : pCheckTerm L1428W L1428Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1428TermPos : ∀ x ∈ L1428Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1428Ctx) L1428W_le L1428W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1428Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1428Shape pshapes_len)
    L1428Shape hpos hfoldPS L1428Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1428Bank {x : Fin 6 → ℝ} (hx : x ∈ L1428Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1428TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1429 -/

def L1429Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1429Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1429Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1429Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1429Cert : NLICert6 := mkRad2Cert L1429Lo L1429Hi L1429Cq L1429Wq

def L1429W : Fin 6 → PInt := rad2W L1429Cert

theorem L1429W_le : ∀ i, (L1429Cert.wq i).toQ ≤ (L1429W i).toQ := rad2W_le _

theorem L1429W_nonneg : ∀ i, 0 ≤ (L1429Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1429Wq i).toQ := by fin_cases i <;> norm_num [L1429Wq, QR.toQ]
  exact h

theorem L1429Shape : L1429Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1429Hlo : ∀ i, ((L1429Lo i).toQ : ℝ) ≤ ((L1429Cq i).toQ : ℝ) := by
  intro i
  have h : (L1429Lo i).toQ ≤ (L1429Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1429Hhi : ∀ i, ((L1429Cq i).toQ : ℝ) ≤ ((L1429Hi i).toQ : ℝ) := by
  intro i
  have h : (L1429Cq i).toQ ≤ (L1429Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1429Hwlo : ∀ i, ((L1429Cq i).toQ : ℝ) - ((L1429Lo i).toQ : ℝ) ≤ ((L1429Wq i).toQ : ℝ) := by
  intro i
  have h : (L1429Cq i).toQ - (L1429Lo i).toQ ≤ (L1429Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1429Hwhi : ∀ i, ((L1429Hi i).toQ : ℝ) - ((L1429Cq i).toQ : ℝ) ≤ ((L1429Wq i).toQ : ℝ) := by
  intro i
  have h : (L1429Hi i).toQ - (L1429Cq i).toQ ≤ (L1429Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1429Ctx : NLCtx L1429Cert :=
  mkCtx L1429Cert L1429Hlo L1429Hhi L1429Hwlo L1429Hwhi

/-- **The packed terminal accepts `L1429`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1429Term : pCheckTerm L1429W L1429Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1429TermPos : ∀ x ∈ L1429Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1429Ctx) L1429W_le L1429W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1429Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1429Shape pshapes_len)
    L1429Shape hpos hfoldPS L1429Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1429Bank {x : Fin 6 → ℝ} (hx : x ∈ L1429Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1429TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1430 -/

def L1430Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1430Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1430Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1430Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1430Cert : NLICert6 := mkRad2Cert L1430Lo L1430Hi L1430Cq L1430Wq

def L1430W : Fin 6 → PInt := rad2W L1430Cert

theorem L1430W_le : ∀ i, (L1430Cert.wq i).toQ ≤ (L1430W i).toQ := rad2W_le _

theorem L1430W_nonneg : ∀ i, 0 ≤ (L1430Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1430Wq i).toQ := by fin_cases i <;> norm_num [L1430Wq, QR.toQ]
  exact h

theorem L1430Shape : L1430Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1430Hlo : ∀ i, ((L1430Lo i).toQ : ℝ) ≤ ((L1430Cq i).toQ : ℝ) := by
  intro i
  have h : (L1430Lo i).toQ ≤ (L1430Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1430Hhi : ∀ i, ((L1430Cq i).toQ : ℝ) ≤ ((L1430Hi i).toQ : ℝ) := by
  intro i
  have h : (L1430Cq i).toQ ≤ (L1430Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1430Hwlo : ∀ i, ((L1430Cq i).toQ : ℝ) - ((L1430Lo i).toQ : ℝ) ≤ ((L1430Wq i).toQ : ℝ) := by
  intro i
  have h : (L1430Cq i).toQ - (L1430Lo i).toQ ≤ (L1430Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1430Hwhi : ∀ i, ((L1430Hi i).toQ : ℝ) - ((L1430Cq i).toQ : ℝ) ≤ ((L1430Wq i).toQ : ℝ) := by
  intro i
  have h : (L1430Hi i).toQ - (L1430Cq i).toQ ≤ (L1430Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1430Ctx : NLCtx L1430Cert :=
  mkCtx L1430Cert L1430Hlo L1430Hhi L1430Hwlo L1430Hwhi

/-- **The packed terminal accepts `L1430`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1430Term : pCheckTerm L1430W L1430Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1430TermPos : ∀ x ∈ L1430Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1430Ctx) L1430W_le L1430W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1430Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1430Shape pshapes_len)
    L1430Shape hpos hfoldPS L1430Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1430Bank {x : Fin 6 → ℝ} (hx : x ∈ L1430Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1430TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1431 -/

def L1431Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1431Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1431Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1431Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1431Cert : NLICert6 := mkRad2Cert L1431Lo L1431Hi L1431Cq L1431Wq

def L1431W : Fin 6 → PInt := rad2W L1431Cert

theorem L1431W_le : ∀ i, (L1431Cert.wq i).toQ ≤ (L1431W i).toQ := rad2W_le _

theorem L1431W_nonneg : ∀ i, 0 ≤ (L1431Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1431Wq i).toQ := by fin_cases i <;> norm_num [L1431Wq, QR.toQ]
  exact h

theorem L1431Shape : L1431Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1431Hlo : ∀ i, ((L1431Lo i).toQ : ℝ) ≤ ((L1431Cq i).toQ : ℝ) := by
  intro i
  have h : (L1431Lo i).toQ ≤ (L1431Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1431Hhi : ∀ i, ((L1431Cq i).toQ : ℝ) ≤ ((L1431Hi i).toQ : ℝ) := by
  intro i
  have h : (L1431Cq i).toQ ≤ (L1431Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1431Hwlo : ∀ i, ((L1431Cq i).toQ : ℝ) - ((L1431Lo i).toQ : ℝ) ≤ ((L1431Wq i).toQ : ℝ) := by
  intro i
  have h : (L1431Cq i).toQ - (L1431Lo i).toQ ≤ (L1431Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1431Hwhi : ∀ i, ((L1431Hi i).toQ : ℝ) - ((L1431Cq i).toQ : ℝ) ≤ ((L1431Wq i).toQ : ℝ) := by
  intro i
  have h : (L1431Hi i).toQ - (L1431Cq i).toQ ≤ (L1431Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1431Ctx : NLCtx L1431Cert :=
  mkCtx L1431Cert L1431Hlo L1431Hhi L1431Hwlo L1431Hwhi

/-- **The packed terminal accepts `L1431`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1431Term : pCheckTerm L1431W L1431Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1431TermPos : ∀ x ∈ L1431Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1431Ctx) L1431W_le L1431W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1431Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1431Shape pshapes_len)
    L1431Shape hpos hfoldPS L1431Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1431Bank {x : Fin 6 → ℝ} (hx : x ∈ L1431Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1431TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1432 -/

def L1432Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1432Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1432Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1432Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1432Cert : NLICert6 := mkRad2Cert L1432Lo L1432Hi L1432Cq L1432Wq

def L1432W : Fin 6 → PInt := rad2W L1432Cert

theorem L1432W_le : ∀ i, (L1432Cert.wq i).toQ ≤ (L1432W i).toQ := rad2W_le _

theorem L1432W_nonneg : ∀ i, 0 ≤ (L1432Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1432Wq i).toQ := by fin_cases i <;> norm_num [L1432Wq, QR.toQ]
  exact h

theorem L1432Shape : L1432Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1432Hlo : ∀ i, ((L1432Lo i).toQ : ℝ) ≤ ((L1432Cq i).toQ : ℝ) := by
  intro i
  have h : (L1432Lo i).toQ ≤ (L1432Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1432Hhi : ∀ i, ((L1432Cq i).toQ : ℝ) ≤ ((L1432Hi i).toQ : ℝ) := by
  intro i
  have h : (L1432Cq i).toQ ≤ (L1432Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1432Hwlo : ∀ i, ((L1432Cq i).toQ : ℝ) - ((L1432Lo i).toQ : ℝ) ≤ ((L1432Wq i).toQ : ℝ) := by
  intro i
  have h : (L1432Cq i).toQ - (L1432Lo i).toQ ≤ (L1432Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1432Hwhi : ∀ i, ((L1432Hi i).toQ : ℝ) - ((L1432Cq i).toQ : ℝ) ≤ ((L1432Wq i).toQ : ℝ) := by
  intro i
  have h : (L1432Hi i).toQ - (L1432Cq i).toQ ≤ (L1432Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1432Ctx : NLCtx L1432Cert :=
  mkCtx L1432Cert L1432Hlo L1432Hhi L1432Hwlo L1432Hwhi

/-- **The packed terminal accepts `L1432`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1432Term : pCheckTerm L1432W L1432Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1432TermPos : ∀ x ∈ L1432Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1432Ctx) L1432W_le L1432W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1432Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1432Shape pshapes_len)
    L1432Shape hpos hfoldPS L1432Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1432Bank {x : Fin 6 → ℝ} (hx : x ∈ L1432Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1432TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1433 -/

def L1433Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1433Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1433Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1433Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1433Cert : NLICert6 := mkRad2Cert L1433Lo L1433Hi L1433Cq L1433Wq

def L1433W : Fin 6 → PInt := rad2W L1433Cert

theorem L1433W_le : ∀ i, (L1433Cert.wq i).toQ ≤ (L1433W i).toQ := rad2W_le _

theorem L1433W_nonneg : ∀ i, 0 ≤ (L1433Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1433Wq i).toQ := by fin_cases i <;> norm_num [L1433Wq, QR.toQ]
  exact h

theorem L1433Shape : L1433Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1433Hlo : ∀ i, ((L1433Lo i).toQ : ℝ) ≤ ((L1433Cq i).toQ : ℝ) := by
  intro i
  have h : (L1433Lo i).toQ ≤ (L1433Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1433Hhi : ∀ i, ((L1433Cq i).toQ : ℝ) ≤ ((L1433Hi i).toQ : ℝ) := by
  intro i
  have h : (L1433Cq i).toQ ≤ (L1433Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1433Hwlo : ∀ i, ((L1433Cq i).toQ : ℝ) - ((L1433Lo i).toQ : ℝ) ≤ ((L1433Wq i).toQ : ℝ) := by
  intro i
  have h : (L1433Cq i).toQ - (L1433Lo i).toQ ≤ (L1433Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1433Hwhi : ∀ i, ((L1433Hi i).toQ : ℝ) - ((L1433Cq i).toQ : ℝ) ≤ ((L1433Wq i).toQ : ℝ) := by
  intro i
  have h : (L1433Hi i).toQ - (L1433Cq i).toQ ≤ (L1433Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1433Ctx : NLCtx L1433Cert :=
  mkCtx L1433Cert L1433Hlo L1433Hhi L1433Hwlo L1433Hwhi

/-- **The packed terminal accepts `L1433`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1433Term : pCheckTerm L1433W L1433Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1433TermPos : ∀ x ∈ L1433Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1433Ctx) L1433W_le L1433W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1433Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1433Shape pshapes_len)
    L1433Shape hpos hfoldPS L1433Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1433Bank {x : Fin 6 → ℝ} (hx : x ∈ L1433Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1433TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1434 -/

def L1434Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1434Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1434Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1434Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1434Cert : NLICert6 := mkRad2Cert L1434Lo L1434Hi L1434Cq L1434Wq

def L1434W : Fin 6 → PInt := rad2W L1434Cert

theorem L1434W_le : ∀ i, (L1434Cert.wq i).toQ ≤ (L1434W i).toQ := rad2W_le _

theorem L1434W_nonneg : ∀ i, 0 ≤ (L1434Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1434Wq i).toQ := by fin_cases i <;> norm_num [L1434Wq, QR.toQ]
  exact h

theorem L1434Shape : L1434Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1434Hlo : ∀ i, ((L1434Lo i).toQ : ℝ) ≤ ((L1434Cq i).toQ : ℝ) := by
  intro i
  have h : (L1434Lo i).toQ ≤ (L1434Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1434Hhi : ∀ i, ((L1434Cq i).toQ : ℝ) ≤ ((L1434Hi i).toQ : ℝ) := by
  intro i
  have h : (L1434Cq i).toQ ≤ (L1434Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1434Hwlo : ∀ i, ((L1434Cq i).toQ : ℝ) - ((L1434Lo i).toQ : ℝ) ≤ ((L1434Wq i).toQ : ℝ) := by
  intro i
  have h : (L1434Cq i).toQ - (L1434Lo i).toQ ≤ (L1434Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1434Hwhi : ∀ i, ((L1434Hi i).toQ : ℝ) - ((L1434Cq i).toQ : ℝ) ≤ ((L1434Wq i).toQ : ℝ) := by
  intro i
  have h : (L1434Hi i).toQ - (L1434Cq i).toQ ≤ (L1434Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1434Ctx : NLCtx L1434Cert :=
  mkCtx L1434Cert L1434Hlo L1434Hhi L1434Hwlo L1434Hwhi

/-- **The packed terminal accepts `L1434`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1434Term : pCheckTerm L1434W L1434Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1434TermPos : ∀ x ∈ L1434Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1434Ctx) L1434W_le L1434W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1434Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1434Shape pshapes_len)
    L1434Shape hpos hfoldPS L1434Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1434Bank {x : Fin 6 → ℝ} (hx : x ∈ L1434Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1434TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1435 -/

def L1435Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1435Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1435Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1435Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1435Cert : NLICert6 := mkRad2Cert L1435Lo L1435Hi L1435Cq L1435Wq

def L1435W : Fin 6 → PInt := rad2W L1435Cert

theorem L1435W_le : ∀ i, (L1435Cert.wq i).toQ ≤ (L1435W i).toQ := rad2W_le _

theorem L1435W_nonneg : ∀ i, 0 ≤ (L1435Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1435Wq i).toQ := by fin_cases i <;> norm_num [L1435Wq, QR.toQ]
  exact h

theorem L1435Shape : L1435Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1435Hlo : ∀ i, ((L1435Lo i).toQ : ℝ) ≤ ((L1435Cq i).toQ : ℝ) := by
  intro i
  have h : (L1435Lo i).toQ ≤ (L1435Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1435Hhi : ∀ i, ((L1435Cq i).toQ : ℝ) ≤ ((L1435Hi i).toQ : ℝ) := by
  intro i
  have h : (L1435Cq i).toQ ≤ (L1435Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1435Hwlo : ∀ i, ((L1435Cq i).toQ : ℝ) - ((L1435Lo i).toQ : ℝ) ≤ ((L1435Wq i).toQ : ℝ) := by
  intro i
  have h : (L1435Cq i).toQ - (L1435Lo i).toQ ≤ (L1435Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1435Hwhi : ∀ i, ((L1435Hi i).toQ : ℝ) - ((L1435Cq i).toQ : ℝ) ≤ ((L1435Wq i).toQ : ℝ) := by
  intro i
  have h : (L1435Hi i).toQ - (L1435Cq i).toQ ≤ (L1435Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1435Ctx : NLCtx L1435Cert :=
  mkCtx L1435Cert L1435Hlo L1435Hhi L1435Hwlo L1435Hwhi

/-- **The packed terminal accepts `L1435`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1435Term : pCheckTerm L1435W L1435Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1435TermPos : ∀ x ∈ L1435Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1435Ctx) L1435W_le L1435W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1435Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1435Shape pshapes_len)
    L1435Shape hpos hfoldPS L1435Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1435Bank {x : Fin 6 → ℝ} (hx : x ∈ L1435Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1435TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1436 -/

def L1436Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1436Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1436Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1436Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1436Cert : NLICert6 := mkRad2Cert L1436Lo L1436Hi L1436Cq L1436Wq

def L1436W : Fin 6 → PInt := rad2W L1436Cert

theorem L1436W_le : ∀ i, (L1436Cert.wq i).toQ ≤ (L1436W i).toQ := rad2W_le _

theorem L1436W_nonneg : ∀ i, 0 ≤ (L1436Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1436Wq i).toQ := by fin_cases i <;> norm_num [L1436Wq, QR.toQ]
  exact h

theorem L1436Shape : L1436Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1436Hlo : ∀ i, ((L1436Lo i).toQ : ℝ) ≤ ((L1436Cq i).toQ : ℝ) := by
  intro i
  have h : (L1436Lo i).toQ ≤ (L1436Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1436Hhi : ∀ i, ((L1436Cq i).toQ : ℝ) ≤ ((L1436Hi i).toQ : ℝ) := by
  intro i
  have h : (L1436Cq i).toQ ≤ (L1436Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1436Hwlo : ∀ i, ((L1436Cq i).toQ : ℝ) - ((L1436Lo i).toQ : ℝ) ≤ ((L1436Wq i).toQ : ℝ) := by
  intro i
  have h : (L1436Cq i).toQ - (L1436Lo i).toQ ≤ (L1436Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1436Hwhi : ∀ i, ((L1436Hi i).toQ : ℝ) - ((L1436Cq i).toQ : ℝ) ≤ ((L1436Wq i).toQ : ℝ) := by
  intro i
  have h : (L1436Hi i).toQ - (L1436Cq i).toQ ≤ (L1436Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1436Ctx : NLCtx L1436Cert :=
  mkCtx L1436Cert L1436Hlo L1436Hhi L1436Hwlo L1436Hwhi

/-- **The packed terminal accepts `L1436`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1436Term : pCheckTerm L1436W L1436Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1436TermPos : ∀ x ∈ L1436Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1436Ctx) L1436W_le L1436W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1436Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1436Shape pshapes_len)
    L1436Shape hpos hfoldPS L1436Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1436Bank {x : Fin 6 → ℝ} (hx : x ∈ L1436Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1436TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1437 -/

def L1437Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1437Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1437Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1437Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1437Cert : NLICert6 := mkRad2Cert L1437Lo L1437Hi L1437Cq L1437Wq

def L1437W : Fin 6 → PInt := rad2W L1437Cert

theorem L1437W_le : ∀ i, (L1437Cert.wq i).toQ ≤ (L1437W i).toQ := rad2W_le _

theorem L1437W_nonneg : ∀ i, 0 ≤ (L1437Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1437Wq i).toQ := by fin_cases i <;> norm_num [L1437Wq, QR.toQ]
  exact h

theorem L1437Shape : L1437Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1437Hlo : ∀ i, ((L1437Lo i).toQ : ℝ) ≤ ((L1437Cq i).toQ : ℝ) := by
  intro i
  have h : (L1437Lo i).toQ ≤ (L1437Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1437Hhi : ∀ i, ((L1437Cq i).toQ : ℝ) ≤ ((L1437Hi i).toQ : ℝ) := by
  intro i
  have h : (L1437Cq i).toQ ≤ (L1437Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1437Hwlo : ∀ i, ((L1437Cq i).toQ : ℝ) - ((L1437Lo i).toQ : ℝ) ≤ ((L1437Wq i).toQ : ℝ) := by
  intro i
  have h : (L1437Cq i).toQ - (L1437Lo i).toQ ≤ (L1437Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1437Hwhi : ∀ i, ((L1437Hi i).toQ : ℝ) - ((L1437Cq i).toQ : ℝ) ≤ ((L1437Wq i).toQ : ℝ) := by
  intro i
  have h : (L1437Hi i).toQ - (L1437Cq i).toQ ≤ (L1437Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1437Ctx : NLCtx L1437Cert :=
  mkCtx L1437Cert L1437Hlo L1437Hhi L1437Hwlo L1437Hwhi

/-- **The packed terminal accepts `L1437`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1437Term : pCheckTerm L1437W L1437Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1437TermPos : ∀ x ∈ L1437Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1437Ctx) L1437W_le L1437W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1437Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1437Shape pshapes_len)
    L1437Shape hpos hfoldPS L1437Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1437Bank {x : Fin 6 → ℝ} (hx : x ∈ L1437Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1437TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1438 -/

def L1438Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1438Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1438Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1438Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1438Cert : NLICert6 := mkRad2Cert L1438Lo L1438Hi L1438Cq L1438Wq

def L1438W : Fin 6 → PInt := rad2W L1438Cert

theorem L1438W_le : ∀ i, (L1438Cert.wq i).toQ ≤ (L1438W i).toQ := rad2W_le _

theorem L1438W_nonneg : ∀ i, 0 ≤ (L1438Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1438Wq i).toQ := by fin_cases i <;> norm_num [L1438Wq, QR.toQ]
  exact h

theorem L1438Shape : L1438Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1438Hlo : ∀ i, ((L1438Lo i).toQ : ℝ) ≤ ((L1438Cq i).toQ : ℝ) := by
  intro i
  have h : (L1438Lo i).toQ ≤ (L1438Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1438Hhi : ∀ i, ((L1438Cq i).toQ : ℝ) ≤ ((L1438Hi i).toQ : ℝ) := by
  intro i
  have h : (L1438Cq i).toQ ≤ (L1438Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1438Hwlo : ∀ i, ((L1438Cq i).toQ : ℝ) - ((L1438Lo i).toQ : ℝ) ≤ ((L1438Wq i).toQ : ℝ) := by
  intro i
  have h : (L1438Cq i).toQ - (L1438Lo i).toQ ≤ (L1438Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1438Hwhi : ∀ i, ((L1438Hi i).toQ : ℝ) - ((L1438Cq i).toQ : ℝ) ≤ ((L1438Wq i).toQ : ℝ) := by
  intro i
  have h : (L1438Hi i).toQ - (L1438Cq i).toQ ≤ (L1438Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1438Ctx : NLCtx L1438Cert :=
  mkCtx L1438Cert L1438Hlo L1438Hhi L1438Hwlo L1438Hwhi

/-- **The packed terminal accepts `L1438`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1438Term : pCheckTerm L1438W L1438Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1438TermPos : ∀ x ∈ L1438Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1438Ctx) L1438W_le L1438W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1438Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1438Shape pshapes_len)
    L1438Shape hpos hfoldPS L1438Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1438Bank {x : Fin 6 → ℝ} (hx : x ∈ L1438Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1438TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1439 -/

def L1439Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1439Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1439Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1439Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1439Cert : NLICert6 := mkRad2Cert L1439Lo L1439Hi L1439Cq L1439Wq

def L1439W : Fin 6 → PInt := rad2W L1439Cert

theorem L1439W_le : ∀ i, (L1439Cert.wq i).toQ ≤ (L1439W i).toQ := rad2W_le _

theorem L1439W_nonneg : ∀ i, 0 ≤ (L1439Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1439Wq i).toQ := by fin_cases i <;> norm_num [L1439Wq, QR.toQ]
  exact h

theorem L1439Shape : L1439Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1439Hlo : ∀ i, ((L1439Lo i).toQ : ℝ) ≤ ((L1439Cq i).toQ : ℝ) := by
  intro i
  have h : (L1439Lo i).toQ ≤ (L1439Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1439Hhi : ∀ i, ((L1439Cq i).toQ : ℝ) ≤ ((L1439Hi i).toQ : ℝ) := by
  intro i
  have h : (L1439Cq i).toQ ≤ (L1439Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1439Hwlo : ∀ i, ((L1439Cq i).toQ : ℝ) - ((L1439Lo i).toQ : ℝ) ≤ ((L1439Wq i).toQ : ℝ) := by
  intro i
  have h : (L1439Cq i).toQ - (L1439Lo i).toQ ≤ (L1439Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1439Hwhi : ∀ i, ((L1439Hi i).toQ : ℝ) - ((L1439Cq i).toQ : ℝ) ≤ ((L1439Wq i).toQ : ℝ) := by
  intro i
  have h : (L1439Hi i).toQ - (L1439Cq i).toQ ≤ (L1439Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1439Ctx : NLCtx L1439Cert :=
  mkCtx L1439Cert L1439Hlo L1439Hhi L1439Hwlo L1439Hwhi

/-- **The packed terminal accepts `L1439`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1439Term : pCheckTerm L1439W L1439Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1439TermPos : ∀ x ∈ L1439Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1439Ctx) L1439W_le L1439W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1439Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1439Shape pshapes_len)
    L1439Shape hpos hfoldPS L1439Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1439Bank {x : Fin 6 → ℝ} (hx : x ∈ L1439Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1439TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
