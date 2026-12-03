/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_202 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3232 -/

def L3232Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3232Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3232Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3232Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3232Cert : NLICert6 := mkRad2Cert L3232Lo L3232Hi L3232Cq L3232Wq

def L3232W : Fin 6 → PInt := rad2W L3232Cert

theorem L3232W_le : ∀ i, (L3232Cert.wq i).toQ ≤ (L3232W i).toQ := rad2W_le _

theorem L3232W_nonneg : ∀ i, 0 ≤ (L3232Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3232Wq i).toQ := by fin_cases i <;> norm_num [L3232Wq, QR.toQ]
  exact h

theorem L3232Shape : L3232Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3232Hlo : ∀ i, ((L3232Lo i).toQ : ℝ) ≤ ((L3232Cq i).toQ : ℝ) := by
  intro i
  have h : (L3232Lo i).toQ ≤ (L3232Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3232Hhi : ∀ i, ((L3232Cq i).toQ : ℝ) ≤ ((L3232Hi i).toQ : ℝ) := by
  intro i
  have h : (L3232Cq i).toQ ≤ (L3232Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3232Hwlo : ∀ i, ((L3232Cq i).toQ : ℝ) - ((L3232Lo i).toQ : ℝ) ≤ ((L3232Wq i).toQ : ℝ) := by
  intro i
  have h : (L3232Cq i).toQ - (L3232Lo i).toQ ≤ (L3232Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3232Hwhi : ∀ i, ((L3232Hi i).toQ : ℝ) - ((L3232Cq i).toQ : ℝ) ≤ ((L3232Wq i).toQ : ℝ) := by
  intro i
  have h : (L3232Hi i).toQ - (L3232Cq i).toQ ≤ (L3232Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3232Ctx : NLCtx L3232Cert :=
  mkCtx L3232Cert L3232Hlo L3232Hhi L3232Hwlo L3232Hwhi

/-- **The packed terminal accepts `L3232`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3232Term : pCheckTerm L3232W L3232Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3232TermPos : ∀ x ∈ L3232Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3232Ctx) L3232W_le L3232W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3232Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3232Shape pshapes_len)
    L3232Shape hpos hfoldPS L3232Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3232Bank {x : Fin 6 → ℝ} (hx : x ∈ L3232Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3232TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3233 -/

def L3233Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3233Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3233Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3233Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3233Cert : NLICert6 := mkRad2Cert L3233Lo L3233Hi L3233Cq L3233Wq

def L3233W : Fin 6 → PInt := rad2W L3233Cert

theorem L3233W_le : ∀ i, (L3233Cert.wq i).toQ ≤ (L3233W i).toQ := rad2W_le _

theorem L3233W_nonneg : ∀ i, 0 ≤ (L3233Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3233Wq i).toQ := by fin_cases i <;> norm_num [L3233Wq, QR.toQ]
  exact h

theorem L3233Shape : L3233Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3233Hlo : ∀ i, ((L3233Lo i).toQ : ℝ) ≤ ((L3233Cq i).toQ : ℝ) := by
  intro i
  have h : (L3233Lo i).toQ ≤ (L3233Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3233Hhi : ∀ i, ((L3233Cq i).toQ : ℝ) ≤ ((L3233Hi i).toQ : ℝ) := by
  intro i
  have h : (L3233Cq i).toQ ≤ (L3233Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3233Hwlo : ∀ i, ((L3233Cq i).toQ : ℝ) - ((L3233Lo i).toQ : ℝ) ≤ ((L3233Wq i).toQ : ℝ) := by
  intro i
  have h : (L3233Cq i).toQ - (L3233Lo i).toQ ≤ (L3233Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3233Hwhi : ∀ i, ((L3233Hi i).toQ : ℝ) - ((L3233Cq i).toQ : ℝ) ≤ ((L3233Wq i).toQ : ℝ) := by
  intro i
  have h : (L3233Hi i).toQ - (L3233Cq i).toQ ≤ (L3233Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3233Ctx : NLCtx L3233Cert :=
  mkCtx L3233Cert L3233Hlo L3233Hhi L3233Hwlo L3233Hwhi

/-- **The packed terminal accepts `L3233`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3233Term : pCheckTerm L3233W L3233Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3233TermPos : ∀ x ∈ L3233Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3233Ctx) L3233W_le L3233W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3233Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3233Shape pshapes_len)
    L3233Shape hpos hfoldPS L3233Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3233Bank {x : Fin 6 → ℝ} (hx : x ∈ L3233Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3233TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3234 -/

def L3234Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3234Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3234Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3234Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3234Cert : NLICert6 := mkRad2Cert L3234Lo L3234Hi L3234Cq L3234Wq

def L3234W : Fin 6 → PInt := rad2W L3234Cert

theorem L3234W_le : ∀ i, (L3234Cert.wq i).toQ ≤ (L3234W i).toQ := rad2W_le _

theorem L3234W_nonneg : ∀ i, 0 ≤ (L3234Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3234Wq i).toQ := by fin_cases i <;> norm_num [L3234Wq, QR.toQ]
  exact h

theorem L3234Shape : L3234Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3234Hlo : ∀ i, ((L3234Lo i).toQ : ℝ) ≤ ((L3234Cq i).toQ : ℝ) := by
  intro i
  have h : (L3234Lo i).toQ ≤ (L3234Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3234Hhi : ∀ i, ((L3234Cq i).toQ : ℝ) ≤ ((L3234Hi i).toQ : ℝ) := by
  intro i
  have h : (L3234Cq i).toQ ≤ (L3234Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3234Hwlo : ∀ i, ((L3234Cq i).toQ : ℝ) - ((L3234Lo i).toQ : ℝ) ≤ ((L3234Wq i).toQ : ℝ) := by
  intro i
  have h : (L3234Cq i).toQ - (L3234Lo i).toQ ≤ (L3234Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3234Hwhi : ∀ i, ((L3234Hi i).toQ : ℝ) - ((L3234Cq i).toQ : ℝ) ≤ ((L3234Wq i).toQ : ℝ) := by
  intro i
  have h : (L3234Hi i).toQ - (L3234Cq i).toQ ≤ (L3234Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3234Ctx : NLCtx L3234Cert :=
  mkCtx L3234Cert L3234Hlo L3234Hhi L3234Hwlo L3234Hwhi

/-- **The packed terminal accepts `L3234`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3234Term : pCheckTerm L3234W L3234Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3234TermPos : ∀ x ∈ L3234Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3234Ctx) L3234W_le L3234W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3234Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3234Shape pshapes_len)
    L3234Shape hpos hfoldPS L3234Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3234Bank {x : Fin 6 → ℝ} (hx : x ∈ L3234Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3234TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3235 -/

def L3235Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3235Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3235Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3235Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3235Cert : NLICert6 := mkRad2Cert L3235Lo L3235Hi L3235Cq L3235Wq

def L3235W : Fin 6 → PInt := rad2W L3235Cert

theorem L3235W_le : ∀ i, (L3235Cert.wq i).toQ ≤ (L3235W i).toQ := rad2W_le _

theorem L3235W_nonneg : ∀ i, 0 ≤ (L3235Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3235Wq i).toQ := by fin_cases i <;> norm_num [L3235Wq, QR.toQ]
  exact h

theorem L3235Shape : L3235Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3235Hlo : ∀ i, ((L3235Lo i).toQ : ℝ) ≤ ((L3235Cq i).toQ : ℝ) := by
  intro i
  have h : (L3235Lo i).toQ ≤ (L3235Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3235Hhi : ∀ i, ((L3235Cq i).toQ : ℝ) ≤ ((L3235Hi i).toQ : ℝ) := by
  intro i
  have h : (L3235Cq i).toQ ≤ (L3235Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3235Hwlo : ∀ i, ((L3235Cq i).toQ : ℝ) - ((L3235Lo i).toQ : ℝ) ≤ ((L3235Wq i).toQ : ℝ) := by
  intro i
  have h : (L3235Cq i).toQ - (L3235Lo i).toQ ≤ (L3235Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3235Hwhi : ∀ i, ((L3235Hi i).toQ : ℝ) - ((L3235Cq i).toQ : ℝ) ≤ ((L3235Wq i).toQ : ℝ) := by
  intro i
  have h : (L3235Hi i).toQ - (L3235Cq i).toQ ≤ (L3235Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3235Ctx : NLCtx L3235Cert :=
  mkCtx L3235Cert L3235Hlo L3235Hhi L3235Hwlo L3235Hwhi

/-- **The packed terminal accepts `L3235`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3235Term : pCheckTerm L3235W L3235Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3235TermPos : ∀ x ∈ L3235Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3235Ctx) L3235W_le L3235W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3235Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3235Shape pshapes_len)
    L3235Shape hpos hfoldPS L3235Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3235Bank {x : Fin 6 → ℝ} (hx : x ∈ L3235Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3235TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3236 -/

def L3236Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3236Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3236Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3236Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3236Cert : NLICert6 := mkRad2Cert L3236Lo L3236Hi L3236Cq L3236Wq

def L3236W : Fin 6 → PInt := rad2W L3236Cert

theorem L3236W_le : ∀ i, (L3236Cert.wq i).toQ ≤ (L3236W i).toQ := rad2W_le _

theorem L3236W_nonneg : ∀ i, 0 ≤ (L3236Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3236Wq i).toQ := by fin_cases i <;> norm_num [L3236Wq, QR.toQ]
  exact h

theorem L3236Shape : L3236Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3236Hlo : ∀ i, ((L3236Lo i).toQ : ℝ) ≤ ((L3236Cq i).toQ : ℝ) := by
  intro i
  have h : (L3236Lo i).toQ ≤ (L3236Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3236Hhi : ∀ i, ((L3236Cq i).toQ : ℝ) ≤ ((L3236Hi i).toQ : ℝ) := by
  intro i
  have h : (L3236Cq i).toQ ≤ (L3236Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3236Hwlo : ∀ i, ((L3236Cq i).toQ : ℝ) - ((L3236Lo i).toQ : ℝ) ≤ ((L3236Wq i).toQ : ℝ) := by
  intro i
  have h : (L3236Cq i).toQ - (L3236Lo i).toQ ≤ (L3236Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3236Hwhi : ∀ i, ((L3236Hi i).toQ : ℝ) - ((L3236Cq i).toQ : ℝ) ≤ ((L3236Wq i).toQ : ℝ) := by
  intro i
  have h : (L3236Hi i).toQ - (L3236Cq i).toQ ≤ (L3236Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3236Ctx : NLCtx L3236Cert :=
  mkCtx L3236Cert L3236Hlo L3236Hhi L3236Hwlo L3236Hwhi

/-- **The packed terminal accepts `L3236`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3236Term : pCheckTerm L3236W L3236Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3236TermPos : ∀ x ∈ L3236Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3236Ctx) L3236W_le L3236W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3236Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3236Shape pshapes_len)
    L3236Shape hpos hfoldPS L3236Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3236Bank {x : Fin 6 → ℝ} (hx : x ∈ L3236Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3236TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3237 -/

def L3237Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3237Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3237Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3237Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3237Cert : NLICert6 := mkRad2Cert L3237Lo L3237Hi L3237Cq L3237Wq

def L3237W : Fin 6 → PInt := rad2W L3237Cert

theorem L3237W_le : ∀ i, (L3237Cert.wq i).toQ ≤ (L3237W i).toQ := rad2W_le _

theorem L3237W_nonneg : ∀ i, 0 ≤ (L3237Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3237Wq i).toQ := by fin_cases i <;> norm_num [L3237Wq, QR.toQ]
  exact h

theorem L3237Shape : L3237Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3237Hlo : ∀ i, ((L3237Lo i).toQ : ℝ) ≤ ((L3237Cq i).toQ : ℝ) := by
  intro i
  have h : (L3237Lo i).toQ ≤ (L3237Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3237Hhi : ∀ i, ((L3237Cq i).toQ : ℝ) ≤ ((L3237Hi i).toQ : ℝ) := by
  intro i
  have h : (L3237Cq i).toQ ≤ (L3237Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3237Hwlo : ∀ i, ((L3237Cq i).toQ : ℝ) - ((L3237Lo i).toQ : ℝ) ≤ ((L3237Wq i).toQ : ℝ) := by
  intro i
  have h : (L3237Cq i).toQ - (L3237Lo i).toQ ≤ (L3237Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3237Hwhi : ∀ i, ((L3237Hi i).toQ : ℝ) - ((L3237Cq i).toQ : ℝ) ≤ ((L3237Wq i).toQ : ℝ) := by
  intro i
  have h : (L3237Hi i).toQ - (L3237Cq i).toQ ≤ (L3237Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3237Ctx : NLCtx L3237Cert :=
  mkCtx L3237Cert L3237Hlo L3237Hhi L3237Hwlo L3237Hwhi

/-- **The packed terminal accepts `L3237`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3237Term : pCheckTerm L3237W L3237Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3237TermPos : ∀ x ∈ L3237Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3237Ctx) L3237W_le L3237W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3237Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3237Shape pshapes_len)
    L3237Shape hpos hfoldPS L3237Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3237Bank {x : Fin 6 → ℝ} (hx : x ∈ L3237Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3237TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3238 -/

def L3238Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3238Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3238Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3238Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3238Cert : NLICert6 := mkRad2Cert L3238Lo L3238Hi L3238Cq L3238Wq

def L3238W : Fin 6 → PInt := rad2W L3238Cert

theorem L3238W_le : ∀ i, (L3238Cert.wq i).toQ ≤ (L3238W i).toQ := rad2W_le _

theorem L3238W_nonneg : ∀ i, 0 ≤ (L3238Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3238Wq i).toQ := by fin_cases i <;> norm_num [L3238Wq, QR.toQ]
  exact h

theorem L3238Shape : L3238Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3238Hlo : ∀ i, ((L3238Lo i).toQ : ℝ) ≤ ((L3238Cq i).toQ : ℝ) := by
  intro i
  have h : (L3238Lo i).toQ ≤ (L3238Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3238Hhi : ∀ i, ((L3238Cq i).toQ : ℝ) ≤ ((L3238Hi i).toQ : ℝ) := by
  intro i
  have h : (L3238Cq i).toQ ≤ (L3238Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3238Hwlo : ∀ i, ((L3238Cq i).toQ : ℝ) - ((L3238Lo i).toQ : ℝ) ≤ ((L3238Wq i).toQ : ℝ) := by
  intro i
  have h : (L3238Cq i).toQ - (L3238Lo i).toQ ≤ (L3238Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3238Hwhi : ∀ i, ((L3238Hi i).toQ : ℝ) - ((L3238Cq i).toQ : ℝ) ≤ ((L3238Wq i).toQ : ℝ) := by
  intro i
  have h : (L3238Hi i).toQ - (L3238Cq i).toQ ≤ (L3238Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3238Ctx : NLCtx L3238Cert :=
  mkCtx L3238Cert L3238Hlo L3238Hhi L3238Hwlo L3238Hwhi

/-- **The packed terminal accepts `L3238`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3238Term : pCheckTerm L3238W L3238Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3238TermPos : ∀ x ∈ L3238Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3238Ctx) L3238W_le L3238W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3238Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3238Shape pshapes_len)
    L3238Shape hpos hfoldPS L3238Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3238Bank {x : Fin 6 → ℝ} (hx : x ∈ L3238Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3238TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3239 -/

def L3239Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3239Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3239Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3239Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3239Cert : NLICert6 := mkRad2Cert L3239Lo L3239Hi L3239Cq L3239Wq

def L3239W : Fin 6 → PInt := rad2W L3239Cert

theorem L3239W_le : ∀ i, (L3239Cert.wq i).toQ ≤ (L3239W i).toQ := rad2W_le _

theorem L3239W_nonneg : ∀ i, 0 ≤ (L3239Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3239Wq i).toQ := by fin_cases i <;> norm_num [L3239Wq, QR.toQ]
  exact h

theorem L3239Shape : L3239Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3239Hlo : ∀ i, ((L3239Lo i).toQ : ℝ) ≤ ((L3239Cq i).toQ : ℝ) := by
  intro i
  have h : (L3239Lo i).toQ ≤ (L3239Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3239Hhi : ∀ i, ((L3239Cq i).toQ : ℝ) ≤ ((L3239Hi i).toQ : ℝ) := by
  intro i
  have h : (L3239Cq i).toQ ≤ (L3239Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3239Hwlo : ∀ i, ((L3239Cq i).toQ : ℝ) - ((L3239Lo i).toQ : ℝ) ≤ ((L3239Wq i).toQ : ℝ) := by
  intro i
  have h : (L3239Cq i).toQ - (L3239Lo i).toQ ≤ (L3239Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3239Hwhi : ∀ i, ((L3239Hi i).toQ : ℝ) - ((L3239Cq i).toQ : ℝ) ≤ ((L3239Wq i).toQ : ℝ) := by
  intro i
  have h : (L3239Hi i).toQ - (L3239Cq i).toQ ≤ (L3239Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3239Ctx : NLCtx L3239Cert :=
  mkCtx L3239Cert L3239Hlo L3239Hhi L3239Hwlo L3239Hwhi

/-- **The packed terminal accepts `L3239`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3239Term : pCheckTerm L3239W L3239Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3239TermPos : ∀ x ∈ L3239Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3239Ctx) L3239W_le L3239W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3239Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3239Shape pshapes_len)
    L3239Shape hpos hfoldPS L3239Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3239Bank {x : Fin 6 → ℝ} (hx : x ∈ L3239Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3239TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3240 -/

def L3240Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3240Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3240Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3240Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3240Cert : NLICert6 := mkRad2Cert L3240Lo L3240Hi L3240Cq L3240Wq

def L3240W : Fin 6 → PInt := rad2W L3240Cert

theorem L3240W_le : ∀ i, (L3240Cert.wq i).toQ ≤ (L3240W i).toQ := rad2W_le _

theorem L3240W_nonneg : ∀ i, 0 ≤ (L3240Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3240Wq i).toQ := by fin_cases i <;> norm_num [L3240Wq, QR.toQ]
  exact h

theorem L3240Shape : L3240Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3240Hlo : ∀ i, ((L3240Lo i).toQ : ℝ) ≤ ((L3240Cq i).toQ : ℝ) := by
  intro i
  have h : (L3240Lo i).toQ ≤ (L3240Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3240Hhi : ∀ i, ((L3240Cq i).toQ : ℝ) ≤ ((L3240Hi i).toQ : ℝ) := by
  intro i
  have h : (L3240Cq i).toQ ≤ (L3240Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3240Hwlo : ∀ i, ((L3240Cq i).toQ : ℝ) - ((L3240Lo i).toQ : ℝ) ≤ ((L3240Wq i).toQ : ℝ) := by
  intro i
  have h : (L3240Cq i).toQ - (L3240Lo i).toQ ≤ (L3240Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3240Hwhi : ∀ i, ((L3240Hi i).toQ : ℝ) - ((L3240Cq i).toQ : ℝ) ≤ ((L3240Wq i).toQ : ℝ) := by
  intro i
  have h : (L3240Hi i).toQ - (L3240Cq i).toQ ≤ (L3240Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3240Ctx : NLCtx L3240Cert :=
  mkCtx L3240Cert L3240Hlo L3240Hhi L3240Hwlo L3240Hwhi

/-- **The packed terminal accepts `L3240`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3240Term : pCheckTerm L3240W L3240Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3240TermPos : ∀ x ∈ L3240Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3240Ctx) L3240W_le L3240W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3240Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3240Shape pshapes_len)
    L3240Shape hpos hfoldPS L3240Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3240Bank {x : Fin 6 → ℝ} (hx : x ∈ L3240Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3240TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3241 -/

def L3241Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3241Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3241Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3241Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3241Cert : NLICert6 := mkRad2Cert L3241Lo L3241Hi L3241Cq L3241Wq

def L3241W : Fin 6 → PInt := rad2W L3241Cert

theorem L3241W_le : ∀ i, (L3241Cert.wq i).toQ ≤ (L3241W i).toQ := rad2W_le _

theorem L3241W_nonneg : ∀ i, 0 ≤ (L3241Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3241Wq i).toQ := by fin_cases i <;> norm_num [L3241Wq, QR.toQ]
  exact h

theorem L3241Shape : L3241Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3241Hlo : ∀ i, ((L3241Lo i).toQ : ℝ) ≤ ((L3241Cq i).toQ : ℝ) := by
  intro i
  have h : (L3241Lo i).toQ ≤ (L3241Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3241Hhi : ∀ i, ((L3241Cq i).toQ : ℝ) ≤ ((L3241Hi i).toQ : ℝ) := by
  intro i
  have h : (L3241Cq i).toQ ≤ (L3241Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3241Hwlo : ∀ i, ((L3241Cq i).toQ : ℝ) - ((L3241Lo i).toQ : ℝ) ≤ ((L3241Wq i).toQ : ℝ) := by
  intro i
  have h : (L3241Cq i).toQ - (L3241Lo i).toQ ≤ (L3241Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3241Hwhi : ∀ i, ((L3241Hi i).toQ : ℝ) - ((L3241Cq i).toQ : ℝ) ≤ ((L3241Wq i).toQ : ℝ) := by
  intro i
  have h : (L3241Hi i).toQ - (L3241Cq i).toQ ≤ (L3241Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3241Ctx : NLCtx L3241Cert :=
  mkCtx L3241Cert L3241Hlo L3241Hhi L3241Hwlo L3241Hwhi

/-- **The packed terminal accepts `L3241`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3241Term : pCheckTerm L3241W L3241Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3241TermPos : ∀ x ∈ L3241Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3241Ctx) L3241W_le L3241W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3241Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3241Shape pshapes_len)
    L3241Shape hpos hfoldPS L3241Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3241Bank {x : Fin 6 → ℝ} (hx : x ∈ L3241Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3241TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3242 -/

def L3242Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3242Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3242Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(208691 : Int), 99999⟩]
def L3242Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3242Cert : NLICert6 := mkRad2Cert L3242Lo L3242Hi L3242Cq L3242Wq

def L3242W : Fin 6 → PInt := rad2W L3242Cert

theorem L3242W_le : ∀ i, (L3242Cert.wq i).toQ ≤ (L3242W i).toQ := rad2W_le _

theorem L3242W_nonneg : ∀ i, 0 ≤ (L3242Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3242Wq i).toQ := by fin_cases i <;> norm_num [L3242Wq, QR.toQ]
  exact h

theorem L3242Shape : L3242Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3242Hlo : ∀ i, ((L3242Lo i).toQ : ℝ) ≤ ((L3242Cq i).toQ : ℝ) := by
  intro i
  have h : (L3242Lo i).toQ ≤ (L3242Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3242Hhi : ∀ i, ((L3242Cq i).toQ : ℝ) ≤ ((L3242Hi i).toQ : ℝ) := by
  intro i
  have h : (L3242Cq i).toQ ≤ (L3242Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3242Hwlo : ∀ i, ((L3242Cq i).toQ : ℝ) - ((L3242Lo i).toQ : ℝ) ≤ ((L3242Wq i).toQ : ℝ) := by
  intro i
  have h : (L3242Cq i).toQ - (L3242Lo i).toQ ≤ (L3242Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3242Hwhi : ∀ i, ((L3242Hi i).toQ : ℝ) - ((L3242Cq i).toQ : ℝ) ≤ ((L3242Wq i).toQ : ℝ) := by
  intro i
  have h : (L3242Hi i).toQ - (L3242Cq i).toQ ≤ (L3242Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3242Ctx : NLCtx L3242Cert :=
  mkCtx L3242Cert L3242Hlo L3242Hhi L3242Hwlo L3242Hwhi

/-- **The packed terminal accepts `L3242`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3242Term : pCheckTerm L3242W L3242Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3242TermPos : ∀ x ∈ L3242Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3242Ctx) L3242W_le L3242W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3242Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3242Shape pshapes_len)
    L3242Shape hpos hfoldPS L3242Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3242Bank {x : Fin 6 → ℝ} (hx : x ∈ L3242Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3242TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3243 -/

def L3243Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3243Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3243Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3243Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3243Cert : NLICert6 := mkRad2Cert L3243Lo L3243Hi L3243Cq L3243Wq

def L3243W : Fin 6 → PInt := rad2W L3243Cert

theorem L3243W_le : ∀ i, (L3243Cert.wq i).toQ ≤ (L3243W i).toQ := rad2W_le _

theorem L3243W_nonneg : ∀ i, 0 ≤ (L3243Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3243Wq i).toQ := by fin_cases i <;> norm_num [L3243Wq, QR.toQ]
  exact h

theorem L3243Shape : L3243Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3243Hlo : ∀ i, ((L3243Lo i).toQ : ℝ) ≤ ((L3243Cq i).toQ : ℝ) := by
  intro i
  have h : (L3243Lo i).toQ ≤ (L3243Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3243Hhi : ∀ i, ((L3243Cq i).toQ : ℝ) ≤ ((L3243Hi i).toQ : ℝ) := by
  intro i
  have h : (L3243Cq i).toQ ≤ (L3243Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3243Hwlo : ∀ i, ((L3243Cq i).toQ : ℝ) - ((L3243Lo i).toQ : ℝ) ≤ ((L3243Wq i).toQ : ℝ) := by
  intro i
  have h : (L3243Cq i).toQ - (L3243Lo i).toQ ≤ (L3243Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3243Hwhi : ∀ i, ((L3243Hi i).toQ : ℝ) - ((L3243Cq i).toQ : ℝ) ≤ ((L3243Wq i).toQ : ℝ) := by
  intro i
  have h : (L3243Hi i).toQ - (L3243Cq i).toQ ≤ (L3243Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3243Ctx : NLCtx L3243Cert :=
  mkCtx L3243Cert L3243Hlo L3243Hhi L3243Hwlo L3243Hwhi

/-- **The packed terminal accepts `L3243`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3243Term : pCheckTerm L3243W L3243Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3243TermPos : ∀ x ∈ L3243Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3243Ctx) L3243W_le L3243W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3243Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3243Shape pshapes_len)
    L3243Shape hpos hfoldPS L3243Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3243Bank {x : Fin 6 → ℝ} (hx : x ∈ L3243Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3243TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3244 -/

def L3244Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3244Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3244Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3244Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3244Cert : NLICert6 := mkRad2Cert L3244Lo L3244Hi L3244Cq L3244Wq

def L3244W : Fin 6 → PInt := rad2W L3244Cert

theorem L3244W_le : ∀ i, (L3244Cert.wq i).toQ ≤ (L3244W i).toQ := rad2W_le _

theorem L3244W_nonneg : ∀ i, 0 ≤ (L3244Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3244Wq i).toQ := by fin_cases i <;> norm_num [L3244Wq, QR.toQ]
  exact h

theorem L3244Shape : L3244Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3244Hlo : ∀ i, ((L3244Lo i).toQ : ℝ) ≤ ((L3244Cq i).toQ : ℝ) := by
  intro i
  have h : (L3244Lo i).toQ ≤ (L3244Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3244Hhi : ∀ i, ((L3244Cq i).toQ : ℝ) ≤ ((L3244Hi i).toQ : ℝ) := by
  intro i
  have h : (L3244Cq i).toQ ≤ (L3244Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3244Hwlo : ∀ i, ((L3244Cq i).toQ : ℝ) - ((L3244Lo i).toQ : ℝ) ≤ ((L3244Wq i).toQ : ℝ) := by
  intro i
  have h : (L3244Cq i).toQ - (L3244Lo i).toQ ≤ (L3244Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3244Hwhi : ∀ i, ((L3244Hi i).toQ : ℝ) - ((L3244Cq i).toQ : ℝ) ≤ ((L3244Wq i).toQ : ℝ) := by
  intro i
  have h : (L3244Hi i).toQ - (L3244Cq i).toQ ≤ (L3244Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3244Ctx : NLCtx L3244Cert :=
  mkCtx L3244Cert L3244Hlo L3244Hhi L3244Hwlo L3244Hwhi

/-- **The packed terminal accepts `L3244`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3244Term : pCheckTerm L3244W L3244Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3244TermPos : ∀ x ∈ L3244Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3244Ctx) L3244W_le L3244W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3244Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3244Shape pshapes_len)
    L3244Shape hpos hfoldPS L3244Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3244Bank {x : Fin 6 → ℝ} (hx : x ∈ L3244Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3244TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3245 -/

def L3245Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3245Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3245Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3245Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3245Cert : NLICert6 := mkRad2Cert L3245Lo L3245Hi L3245Cq L3245Wq

def L3245W : Fin 6 → PInt := rad2W L3245Cert

theorem L3245W_le : ∀ i, (L3245Cert.wq i).toQ ≤ (L3245W i).toQ := rad2W_le _

theorem L3245W_nonneg : ∀ i, 0 ≤ (L3245Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3245Wq i).toQ := by fin_cases i <;> norm_num [L3245Wq, QR.toQ]
  exact h

theorem L3245Shape : L3245Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3245Hlo : ∀ i, ((L3245Lo i).toQ : ℝ) ≤ ((L3245Cq i).toQ : ℝ) := by
  intro i
  have h : (L3245Lo i).toQ ≤ (L3245Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3245Hhi : ∀ i, ((L3245Cq i).toQ : ℝ) ≤ ((L3245Hi i).toQ : ℝ) := by
  intro i
  have h : (L3245Cq i).toQ ≤ (L3245Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3245Hwlo : ∀ i, ((L3245Cq i).toQ : ℝ) - ((L3245Lo i).toQ : ℝ) ≤ ((L3245Wq i).toQ : ℝ) := by
  intro i
  have h : (L3245Cq i).toQ - (L3245Lo i).toQ ≤ (L3245Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3245Hwhi : ∀ i, ((L3245Hi i).toQ : ℝ) - ((L3245Cq i).toQ : ℝ) ≤ ((L3245Wq i).toQ : ℝ) := by
  intro i
  have h : (L3245Hi i).toQ - (L3245Cq i).toQ ≤ (L3245Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3245Ctx : NLCtx L3245Cert :=
  mkCtx L3245Cert L3245Hlo L3245Hhi L3245Hwlo L3245Hwhi

/-- **The packed terminal accepts `L3245`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3245Term : pCheckTerm L3245W L3245Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3245TermPos : ∀ x ∈ L3245Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3245Ctx) L3245W_le L3245W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3245Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3245Shape pshapes_len)
    L3245Shape hpos hfoldPS L3245Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3245Bank {x : Fin 6 → ℝ} (hx : x ∈ L3245Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3245TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3246 -/

def L3246Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3246Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3246Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L3246Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3246Cert : NLICert6 := mkRad2Cert L3246Lo L3246Hi L3246Cq L3246Wq

def L3246W : Fin 6 → PInt := rad2W L3246Cert

theorem L3246W_le : ∀ i, (L3246Cert.wq i).toQ ≤ (L3246W i).toQ := rad2W_le _

theorem L3246W_nonneg : ∀ i, 0 ≤ (L3246Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3246Wq i).toQ := by fin_cases i <;> norm_num [L3246Wq, QR.toQ]
  exact h

theorem L3246Shape : L3246Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3246Hlo : ∀ i, ((L3246Lo i).toQ : ℝ) ≤ ((L3246Cq i).toQ : ℝ) := by
  intro i
  have h : (L3246Lo i).toQ ≤ (L3246Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3246Hhi : ∀ i, ((L3246Cq i).toQ : ℝ) ≤ ((L3246Hi i).toQ : ℝ) := by
  intro i
  have h : (L3246Cq i).toQ ≤ (L3246Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3246Hwlo : ∀ i, ((L3246Cq i).toQ : ℝ) - ((L3246Lo i).toQ : ℝ) ≤ ((L3246Wq i).toQ : ℝ) := by
  intro i
  have h : (L3246Cq i).toQ - (L3246Lo i).toQ ≤ (L3246Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3246Hwhi : ∀ i, ((L3246Hi i).toQ : ℝ) - ((L3246Cq i).toQ : ℝ) ≤ ((L3246Wq i).toQ : ℝ) := by
  intro i
  have h : (L3246Hi i).toQ - (L3246Cq i).toQ ≤ (L3246Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3246Ctx : NLCtx L3246Cert :=
  mkCtx L3246Cert L3246Hlo L3246Hhi L3246Hwlo L3246Hwhi

/-- **The packed terminal accepts `L3246`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3246Term : pCheckTerm L3246W L3246Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3246TermPos : ∀ x ∈ L3246Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3246Ctx) L3246W_le L3246W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3246Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3246Shape pshapes_len)
    L3246Shape hpos hfoldPS L3246Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3246Bank {x : Fin 6 → ℝ} (hx : x ∈ L3246Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3246TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3247 -/

def L3247Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3247Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3247Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3247Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3247Cert : NLICert6 := mkRad2Cert L3247Lo L3247Hi L3247Cq L3247Wq

def L3247W : Fin 6 → PInt := rad2W L3247Cert

theorem L3247W_le : ∀ i, (L3247Cert.wq i).toQ ≤ (L3247W i).toQ := rad2W_le _

theorem L3247W_nonneg : ∀ i, 0 ≤ (L3247Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3247Wq i).toQ := by fin_cases i <;> norm_num [L3247Wq, QR.toQ]
  exact h

theorem L3247Shape : L3247Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3247Hlo : ∀ i, ((L3247Lo i).toQ : ℝ) ≤ ((L3247Cq i).toQ : ℝ) := by
  intro i
  have h : (L3247Lo i).toQ ≤ (L3247Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3247Hhi : ∀ i, ((L3247Cq i).toQ : ℝ) ≤ ((L3247Hi i).toQ : ℝ) := by
  intro i
  have h : (L3247Cq i).toQ ≤ (L3247Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3247Hwlo : ∀ i, ((L3247Cq i).toQ : ℝ) - ((L3247Lo i).toQ : ℝ) ≤ ((L3247Wq i).toQ : ℝ) := by
  intro i
  have h : (L3247Cq i).toQ - (L3247Lo i).toQ ≤ (L3247Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3247Hwhi : ∀ i, ((L3247Hi i).toQ : ℝ) - ((L3247Cq i).toQ : ℝ) ≤ ((L3247Wq i).toQ : ℝ) := by
  intro i
  have h : (L3247Hi i).toQ - (L3247Cq i).toQ ≤ (L3247Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3247Ctx : NLCtx L3247Cert :=
  mkCtx L3247Cert L3247Hlo L3247Hhi L3247Hwlo L3247Hwhi

/-- **The packed terminal accepts `L3247`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3247Term : pCheckTerm L3247W L3247Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3247TermPos : ∀ x ∈ L3247Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3247Ctx) L3247W_le L3247W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3247Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3247Shape pshapes_len)
    L3247Shape hpos hfoldPS L3247Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3247Bank {x : Fin 6 → ℝ} (hx : x ∈ L3247Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3247TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
