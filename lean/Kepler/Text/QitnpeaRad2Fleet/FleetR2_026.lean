/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_026 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0416 -/

def L0416Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0416Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0416Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0416Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0416Cert : NLICert6 := mkRad2Cert L0416Lo L0416Hi L0416Cq L0416Wq

def L0416W : Fin 6 → PInt := rad2W L0416Cert

theorem L0416W_le : ∀ i, (L0416Cert.wq i).toQ ≤ (L0416W i).toQ := rad2W_le _

theorem L0416W_nonneg : ∀ i, 0 ≤ (L0416Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0416Wq i).toQ := by fin_cases i <;> norm_num [L0416Wq, QR.toQ]
  exact h

theorem L0416Shape : L0416Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0416Hlo : ∀ i, ((L0416Lo i).toQ : ℝ) ≤ ((L0416Cq i).toQ : ℝ) := by
  intro i
  have h : (L0416Lo i).toQ ≤ (L0416Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0416Hhi : ∀ i, ((L0416Cq i).toQ : ℝ) ≤ ((L0416Hi i).toQ : ℝ) := by
  intro i
  have h : (L0416Cq i).toQ ≤ (L0416Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0416Hwlo : ∀ i, ((L0416Cq i).toQ : ℝ) - ((L0416Lo i).toQ : ℝ) ≤ ((L0416Wq i).toQ : ℝ) := by
  intro i
  have h : (L0416Cq i).toQ - (L0416Lo i).toQ ≤ (L0416Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0416Hwhi : ∀ i, ((L0416Hi i).toQ : ℝ) - ((L0416Cq i).toQ : ℝ) ≤ ((L0416Wq i).toQ : ℝ) := by
  intro i
  have h : (L0416Hi i).toQ - (L0416Cq i).toQ ≤ (L0416Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0416Ctx : NLCtx L0416Cert :=
  mkCtx L0416Cert L0416Hlo L0416Hhi L0416Hwlo L0416Hwhi

/-- **The packed terminal accepts `L0416`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0416Term : pCheckTerm L0416W L0416Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0416TermPos : ∀ x ∈ L0416Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0416Ctx) L0416W_le L0416W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0416Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0416Shape pshapes_len)
    L0416Shape hpos hfoldPS L0416Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0416Bank {x : Fin 6 → ℝ} (hx : x ∈ L0416Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0416TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0417 -/

def L0417Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0417Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0417Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0417Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0417Cert : NLICert6 := mkRad2Cert L0417Lo L0417Hi L0417Cq L0417Wq

def L0417W : Fin 6 → PInt := rad2W L0417Cert

theorem L0417W_le : ∀ i, (L0417Cert.wq i).toQ ≤ (L0417W i).toQ := rad2W_le _

theorem L0417W_nonneg : ∀ i, 0 ≤ (L0417Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0417Wq i).toQ := by fin_cases i <;> norm_num [L0417Wq, QR.toQ]
  exact h

theorem L0417Shape : L0417Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0417Hlo : ∀ i, ((L0417Lo i).toQ : ℝ) ≤ ((L0417Cq i).toQ : ℝ) := by
  intro i
  have h : (L0417Lo i).toQ ≤ (L0417Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0417Hhi : ∀ i, ((L0417Cq i).toQ : ℝ) ≤ ((L0417Hi i).toQ : ℝ) := by
  intro i
  have h : (L0417Cq i).toQ ≤ (L0417Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0417Hwlo : ∀ i, ((L0417Cq i).toQ : ℝ) - ((L0417Lo i).toQ : ℝ) ≤ ((L0417Wq i).toQ : ℝ) := by
  intro i
  have h : (L0417Cq i).toQ - (L0417Lo i).toQ ≤ (L0417Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0417Hwhi : ∀ i, ((L0417Hi i).toQ : ℝ) - ((L0417Cq i).toQ : ℝ) ≤ ((L0417Wq i).toQ : ℝ) := by
  intro i
  have h : (L0417Hi i).toQ - (L0417Cq i).toQ ≤ (L0417Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0417Ctx : NLCtx L0417Cert :=
  mkCtx L0417Cert L0417Hlo L0417Hhi L0417Hwlo L0417Hwhi

/-- **The packed terminal accepts `L0417`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0417Term : pCheckTerm L0417W L0417Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0417TermPos : ∀ x ∈ L0417Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0417Ctx) L0417W_le L0417W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0417Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0417Shape pshapes_len)
    L0417Shape hpos hfoldPS L0417Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0417Bank {x : Fin 6 → ℝ} (hx : x ∈ L0417Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0417TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0418 -/

def L0418Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0418Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(208691 : Int), 99999⟩]
def L0418Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0418Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0418Cert : NLICert6 := mkRad2Cert L0418Lo L0418Hi L0418Cq L0418Wq

def L0418W : Fin 6 → PInt := rad2W L0418Cert

theorem L0418W_le : ∀ i, (L0418Cert.wq i).toQ ≤ (L0418W i).toQ := rad2W_le _

theorem L0418W_nonneg : ∀ i, 0 ≤ (L0418Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0418Wq i).toQ := by fin_cases i <;> norm_num [L0418Wq, QR.toQ]
  exact h

theorem L0418Shape : L0418Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0418Hlo : ∀ i, ((L0418Lo i).toQ : ℝ) ≤ ((L0418Cq i).toQ : ℝ) := by
  intro i
  have h : (L0418Lo i).toQ ≤ (L0418Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0418Hhi : ∀ i, ((L0418Cq i).toQ : ℝ) ≤ ((L0418Hi i).toQ : ℝ) := by
  intro i
  have h : (L0418Cq i).toQ ≤ (L0418Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0418Hwlo : ∀ i, ((L0418Cq i).toQ : ℝ) - ((L0418Lo i).toQ : ℝ) ≤ ((L0418Wq i).toQ : ℝ) := by
  intro i
  have h : (L0418Cq i).toQ - (L0418Lo i).toQ ≤ (L0418Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0418Hwhi : ∀ i, ((L0418Hi i).toQ : ℝ) - ((L0418Cq i).toQ : ℝ) ≤ ((L0418Wq i).toQ : ℝ) := by
  intro i
  have h : (L0418Hi i).toQ - (L0418Cq i).toQ ≤ (L0418Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0418Ctx : NLCtx L0418Cert :=
  mkCtx L0418Cert L0418Hlo L0418Hhi L0418Hwlo L0418Hwhi

/-- **The packed terminal accepts `L0418`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0418Term : pCheckTerm L0418W L0418Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0418TermPos : ∀ x ∈ L0418Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0418Ctx) L0418W_le L0418W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0418Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0418Shape pshapes_len)
    L0418Shape hpos hfoldPS L0418Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0418Bank {x : Fin 6 → ℝ} (hx : x ∈ L0418Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0418TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0419 -/

def L0419Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0419Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0419Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0419Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0419Cert : NLICert6 := mkRad2Cert L0419Lo L0419Hi L0419Cq L0419Wq

def L0419W : Fin 6 → PInt := rad2W L0419Cert

theorem L0419W_le : ∀ i, (L0419Cert.wq i).toQ ≤ (L0419W i).toQ := rad2W_le _

theorem L0419W_nonneg : ∀ i, 0 ≤ (L0419Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0419Wq i).toQ := by fin_cases i <;> norm_num [L0419Wq, QR.toQ]
  exact h

theorem L0419Shape : L0419Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0419Hlo : ∀ i, ((L0419Lo i).toQ : ℝ) ≤ ((L0419Cq i).toQ : ℝ) := by
  intro i
  have h : (L0419Lo i).toQ ≤ (L0419Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0419Hhi : ∀ i, ((L0419Cq i).toQ : ℝ) ≤ ((L0419Hi i).toQ : ℝ) := by
  intro i
  have h : (L0419Cq i).toQ ≤ (L0419Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0419Hwlo : ∀ i, ((L0419Cq i).toQ : ℝ) - ((L0419Lo i).toQ : ℝ) ≤ ((L0419Wq i).toQ : ℝ) := by
  intro i
  have h : (L0419Cq i).toQ - (L0419Lo i).toQ ≤ (L0419Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0419Hwhi : ∀ i, ((L0419Hi i).toQ : ℝ) - ((L0419Cq i).toQ : ℝ) ≤ ((L0419Wq i).toQ : ℝ) := by
  intro i
  have h : (L0419Hi i).toQ - (L0419Cq i).toQ ≤ (L0419Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0419Ctx : NLCtx L0419Cert :=
  mkCtx L0419Cert L0419Hlo L0419Hhi L0419Hwlo L0419Hwhi

/-- **The packed terminal accepts `L0419`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0419Term : pCheckTerm L0419W L0419Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0419TermPos : ∀ x ∈ L0419Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0419Ctx) L0419W_le L0419W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0419Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0419Shape pshapes_len)
    L0419Shape hpos hfoldPS L0419Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0419Bank {x : Fin 6 → ℝ} (hx : x ∈ L0419Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0419TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0420 -/

def L0420Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0420Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0420Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0420Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0420Cert : NLICert6 := mkRad2Cert L0420Lo L0420Hi L0420Cq L0420Wq

def L0420W : Fin 6 → PInt := rad2W L0420Cert

theorem L0420W_le : ∀ i, (L0420Cert.wq i).toQ ≤ (L0420W i).toQ := rad2W_le _

theorem L0420W_nonneg : ∀ i, 0 ≤ (L0420Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0420Wq i).toQ := by fin_cases i <;> norm_num [L0420Wq, QR.toQ]
  exact h

theorem L0420Shape : L0420Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0420Hlo : ∀ i, ((L0420Lo i).toQ : ℝ) ≤ ((L0420Cq i).toQ : ℝ) := by
  intro i
  have h : (L0420Lo i).toQ ≤ (L0420Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0420Hhi : ∀ i, ((L0420Cq i).toQ : ℝ) ≤ ((L0420Hi i).toQ : ℝ) := by
  intro i
  have h : (L0420Cq i).toQ ≤ (L0420Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0420Hwlo : ∀ i, ((L0420Cq i).toQ : ℝ) - ((L0420Lo i).toQ : ℝ) ≤ ((L0420Wq i).toQ : ℝ) := by
  intro i
  have h : (L0420Cq i).toQ - (L0420Lo i).toQ ≤ (L0420Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0420Hwhi : ∀ i, ((L0420Hi i).toQ : ℝ) - ((L0420Cq i).toQ : ℝ) ≤ ((L0420Wq i).toQ : ℝ) := by
  intro i
  have h : (L0420Hi i).toQ - (L0420Cq i).toQ ≤ (L0420Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0420Ctx : NLCtx L0420Cert :=
  mkCtx L0420Cert L0420Hlo L0420Hhi L0420Hwlo L0420Hwhi

/-- **The packed terminal accepts `L0420`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0420Term : pCheckTerm L0420W L0420Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0420TermPos : ∀ x ∈ L0420Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0420Ctx) L0420W_le L0420W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0420Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0420Shape pshapes_len)
    L0420Shape hpos hfoldPS L0420Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0420Bank {x : Fin 6 → ℝ} (hx : x ∈ L0420Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0420TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0421 -/

def L0421Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0421Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0421Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0421Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0421Cert : NLICert6 := mkRad2Cert L0421Lo L0421Hi L0421Cq L0421Wq

def L0421W : Fin 6 → PInt := rad2W L0421Cert

theorem L0421W_le : ∀ i, (L0421Cert.wq i).toQ ≤ (L0421W i).toQ := rad2W_le _

theorem L0421W_nonneg : ∀ i, 0 ≤ (L0421Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0421Wq i).toQ := by fin_cases i <;> norm_num [L0421Wq, QR.toQ]
  exact h

theorem L0421Shape : L0421Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0421Hlo : ∀ i, ((L0421Lo i).toQ : ℝ) ≤ ((L0421Cq i).toQ : ℝ) := by
  intro i
  have h : (L0421Lo i).toQ ≤ (L0421Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0421Hhi : ∀ i, ((L0421Cq i).toQ : ℝ) ≤ ((L0421Hi i).toQ : ℝ) := by
  intro i
  have h : (L0421Cq i).toQ ≤ (L0421Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0421Hwlo : ∀ i, ((L0421Cq i).toQ : ℝ) - ((L0421Lo i).toQ : ℝ) ≤ ((L0421Wq i).toQ : ℝ) := by
  intro i
  have h : (L0421Cq i).toQ - (L0421Lo i).toQ ≤ (L0421Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0421Hwhi : ∀ i, ((L0421Hi i).toQ : ℝ) - ((L0421Cq i).toQ : ℝ) ≤ ((L0421Wq i).toQ : ℝ) := by
  intro i
  have h : (L0421Hi i).toQ - (L0421Cq i).toQ ≤ (L0421Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0421Ctx : NLCtx L0421Cert :=
  mkCtx L0421Cert L0421Hlo L0421Hhi L0421Hwlo L0421Hwhi

/-- **The packed terminal accepts `L0421`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0421Term : pCheckTerm L0421W L0421Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0421TermPos : ∀ x ∈ L0421Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0421Ctx) L0421W_le L0421W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0421Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0421Shape pshapes_len)
    L0421Shape hpos hfoldPS L0421Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0421Bank {x : Fin 6 → ℝ} (hx : x ∈ L0421Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0421TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0422 -/

def L0422Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0422Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0422Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0422Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0422Cert : NLICert6 := mkRad2Cert L0422Lo L0422Hi L0422Cq L0422Wq

def L0422W : Fin 6 → PInt := rad2W L0422Cert

theorem L0422W_le : ∀ i, (L0422Cert.wq i).toQ ≤ (L0422W i).toQ := rad2W_le _

theorem L0422W_nonneg : ∀ i, 0 ≤ (L0422Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0422Wq i).toQ := by fin_cases i <;> norm_num [L0422Wq, QR.toQ]
  exact h

theorem L0422Shape : L0422Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0422Hlo : ∀ i, ((L0422Lo i).toQ : ℝ) ≤ ((L0422Cq i).toQ : ℝ) := by
  intro i
  have h : (L0422Lo i).toQ ≤ (L0422Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0422Hhi : ∀ i, ((L0422Cq i).toQ : ℝ) ≤ ((L0422Hi i).toQ : ℝ) := by
  intro i
  have h : (L0422Cq i).toQ ≤ (L0422Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0422Hwlo : ∀ i, ((L0422Cq i).toQ : ℝ) - ((L0422Lo i).toQ : ℝ) ≤ ((L0422Wq i).toQ : ℝ) := by
  intro i
  have h : (L0422Cq i).toQ - (L0422Lo i).toQ ≤ (L0422Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0422Hwhi : ∀ i, ((L0422Hi i).toQ : ℝ) - ((L0422Cq i).toQ : ℝ) ≤ ((L0422Wq i).toQ : ℝ) := by
  intro i
  have h : (L0422Hi i).toQ - (L0422Cq i).toQ ≤ (L0422Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0422Ctx : NLCtx L0422Cert :=
  mkCtx L0422Cert L0422Hlo L0422Hhi L0422Hwlo L0422Hwhi

/-- **The packed terminal accepts `L0422`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0422Term : pCheckTerm L0422W L0422Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0422TermPos : ∀ x ∈ L0422Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0422Ctx) L0422W_le L0422W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0422Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0422Shape pshapes_len)
    L0422Shape hpos hfoldPS L0422Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0422Bank {x : Fin 6 → ℝ} (hx : x ∈ L0422Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0422TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0423 -/

def L0423Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0423Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0423Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0423Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0423Cert : NLICert6 := mkRad2Cert L0423Lo L0423Hi L0423Cq L0423Wq

def L0423W : Fin 6 → PInt := rad2W L0423Cert

theorem L0423W_le : ∀ i, (L0423Cert.wq i).toQ ≤ (L0423W i).toQ := rad2W_le _

theorem L0423W_nonneg : ∀ i, 0 ≤ (L0423Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0423Wq i).toQ := by fin_cases i <;> norm_num [L0423Wq, QR.toQ]
  exact h

theorem L0423Shape : L0423Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0423Hlo : ∀ i, ((L0423Lo i).toQ : ℝ) ≤ ((L0423Cq i).toQ : ℝ) := by
  intro i
  have h : (L0423Lo i).toQ ≤ (L0423Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0423Hhi : ∀ i, ((L0423Cq i).toQ : ℝ) ≤ ((L0423Hi i).toQ : ℝ) := by
  intro i
  have h : (L0423Cq i).toQ ≤ (L0423Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0423Hwlo : ∀ i, ((L0423Cq i).toQ : ℝ) - ((L0423Lo i).toQ : ℝ) ≤ ((L0423Wq i).toQ : ℝ) := by
  intro i
  have h : (L0423Cq i).toQ - (L0423Lo i).toQ ≤ (L0423Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0423Hwhi : ∀ i, ((L0423Hi i).toQ : ℝ) - ((L0423Cq i).toQ : ℝ) ≤ ((L0423Wq i).toQ : ℝ) := by
  intro i
  have h : (L0423Hi i).toQ - (L0423Cq i).toQ ≤ (L0423Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0423Ctx : NLCtx L0423Cert :=
  mkCtx L0423Cert L0423Hlo L0423Hhi L0423Hwlo L0423Hwhi

/-- **The packed terminal accepts `L0423`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0423Term : pCheckTerm L0423W L0423Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0423TermPos : ∀ x ∈ L0423Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0423Ctx) L0423W_le L0423W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0423Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0423Shape pshapes_len)
    L0423Shape hpos hfoldPS L0423Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0423Bank {x : Fin 6 → ℝ} (hx : x ∈ L0423Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0423TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0424 -/

def L0424Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0424Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0424Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0424Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0424Cert : NLICert6 := mkRad2Cert L0424Lo L0424Hi L0424Cq L0424Wq

def L0424W : Fin 6 → PInt := rad2W L0424Cert

theorem L0424W_le : ∀ i, (L0424Cert.wq i).toQ ≤ (L0424W i).toQ := rad2W_le _

theorem L0424W_nonneg : ∀ i, 0 ≤ (L0424Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0424Wq i).toQ := by fin_cases i <;> norm_num [L0424Wq, QR.toQ]
  exact h

theorem L0424Shape : L0424Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0424Hlo : ∀ i, ((L0424Lo i).toQ : ℝ) ≤ ((L0424Cq i).toQ : ℝ) := by
  intro i
  have h : (L0424Lo i).toQ ≤ (L0424Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0424Hhi : ∀ i, ((L0424Cq i).toQ : ℝ) ≤ ((L0424Hi i).toQ : ℝ) := by
  intro i
  have h : (L0424Cq i).toQ ≤ (L0424Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0424Hwlo : ∀ i, ((L0424Cq i).toQ : ℝ) - ((L0424Lo i).toQ : ℝ) ≤ ((L0424Wq i).toQ : ℝ) := by
  intro i
  have h : (L0424Cq i).toQ - (L0424Lo i).toQ ≤ (L0424Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0424Hwhi : ∀ i, ((L0424Hi i).toQ : ℝ) - ((L0424Cq i).toQ : ℝ) ≤ ((L0424Wq i).toQ : ℝ) := by
  intro i
  have h : (L0424Hi i).toQ - (L0424Cq i).toQ ≤ (L0424Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0424Ctx : NLCtx L0424Cert :=
  mkCtx L0424Cert L0424Hlo L0424Hhi L0424Hwlo L0424Hwhi

/-- **The packed terminal accepts `L0424`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0424Term : pCheckTerm L0424W L0424Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0424TermPos : ∀ x ∈ L0424Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0424Ctx) L0424W_le L0424W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0424Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0424Shape pshapes_len)
    L0424Shape hpos hfoldPS L0424Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0424Bank {x : Fin 6 → ℝ} (hx : x ∈ L0424Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0424TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0425 -/

def L0425Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0425Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0425Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0425Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0425Cert : NLICert6 := mkRad2Cert L0425Lo L0425Hi L0425Cq L0425Wq

def L0425W : Fin 6 → PInt := rad2W L0425Cert

theorem L0425W_le : ∀ i, (L0425Cert.wq i).toQ ≤ (L0425W i).toQ := rad2W_le _

theorem L0425W_nonneg : ∀ i, 0 ≤ (L0425Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0425Wq i).toQ := by fin_cases i <;> norm_num [L0425Wq, QR.toQ]
  exact h

theorem L0425Shape : L0425Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0425Hlo : ∀ i, ((L0425Lo i).toQ : ℝ) ≤ ((L0425Cq i).toQ : ℝ) := by
  intro i
  have h : (L0425Lo i).toQ ≤ (L0425Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0425Hhi : ∀ i, ((L0425Cq i).toQ : ℝ) ≤ ((L0425Hi i).toQ : ℝ) := by
  intro i
  have h : (L0425Cq i).toQ ≤ (L0425Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0425Hwlo : ∀ i, ((L0425Cq i).toQ : ℝ) - ((L0425Lo i).toQ : ℝ) ≤ ((L0425Wq i).toQ : ℝ) := by
  intro i
  have h : (L0425Cq i).toQ - (L0425Lo i).toQ ≤ (L0425Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0425Hwhi : ∀ i, ((L0425Hi i).toQ : ℝ) - ((L0425Cq i).toQ : ℝ) ≤ ((L0425Wq i).toQ : ℝ) := by
  intro i
  have h : (L0425Hi i).toQ - (L0425Cq i).toQ ≤ (L0425Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0425Ctx : NLCtx L0425Cert :=
  mkCtx L0425Cert L0425Hlo L0425Hhi L0425Hwlo L0425Hwhi

/-- **The packed terminal accepts `L0425`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0425Term : pCheckTerm L0425W L0425Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0425TermPos : ∀ x ∈ L0425Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0425Ctx) L0425W_le L0425W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0425Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0425Shape pshapes_len)
    L0425Shape hpos hfoldPS L0425Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0425Bank {x : Fin 6 → ℝ} (hx : x ∈ L0425Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0425TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0426 -/

def L0426Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0426Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0426Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0426Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0426Cert : NLICert6 := mkRad2Cert L0426Lo L0426Hi L0426Cq L0426Wq

def L0426W : Fin 6 → PInt := rad2W L0426Cert

theorem L0426W_le : ∀ i, (L0426Cert.wq i).toQ ≤ (L0426W i).toQ := rad2W_le _

theorem L0426W_nonneg : ∀ i, 0 ≤ (L0426Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0426Wq i).toQ := by fin_cases i <;> norm_num [L0426Wq, QR.toQ]
  exact h

theorem L0426Shape : L0426Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0426Hlo : ∀ i, ((L0426Lo i).toQ : ℝ) ≤ ((L0426Cq i).toQ : ℝ) := by
  intro i
  have h : (L0426Lo i).toQ ≤ (L0426Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0426Hhi : ∀ i, ((L0426Cq i).toQ : ℝ) ≤ ((L0426Hi i).toQ : ℝ) := by
  intro i
  have h : (L0426Cq i).toQ ≤ (L0426Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0426Hwlo : ∀ i, ((L0426Cq i).toQ : ℝ) - ((L0426Lo i).toQ : ℝ) ≤ ((L0426Wq i).toQ : ℝ) := by
  intro i
  have h : (L0426Cq i).toQ - (L0426Lo i).toQ ≤ (L0426Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0426Hwhi : ∀ i, ((L0426Hi i).toQ : ℝ) - ((L0426Cq i).toQ : ℝ) ≤ ((L0426Wq i).toQ : ℝ) := by
  intro i
  have h : (L0426Hi i).toQ - (L0426Cq i).toQ ≤ (L0426Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0426Ctx : NLCtx L0426Cert :=
  mkCtx L0426Cert L0426Hlo L0426Hhi L0426Hwlo L0426Hwhi

/-- **The packed terminal accepts `L0426`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0426Term : pCheckTerm L0426W L0426Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0426TermPos : ∀ x ∈ L0426Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0426Ctx) L0426W_le L0426W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0426Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0426Shape pshapes_len)
    L0426Shape hpos hfoldPS L0426Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0426Bank {x : Fin 6 → ℝ} (hx : x ∈ L0426Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0426TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0427 -/

def L0427Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0427Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0427Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0427Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0427Cert : NLICert6 := mkRad2Cert L0427Lo L0427Hi L0427Cq L0427Wq

def L0427W : Fin 6 → PInt := rad2W L0427Cert

theorem L0427W_le : ∀ i, (L0427Cert.wq i).toQ ≤ (L0427W i).toQ := rad2W_le _

theorem L0427W_nonneg : ∀ i, 0 ≤ (L0427Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0427Wq i).toQ := by fin_cases i <;> norm_num [L0427Wq, QR.toQ]
  exact h

theorem L0427Shape : L0427Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0427Hlo : ∀ i, ((L0427Lo i).toQ : ℝ) ≤ ((L0427Cq i).toQ : ℝ) := by
  intro i
  have h : (L0427Lo i).toQ ≤ (L0427Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0427Hhi : ∀ i, ((L0427Cq i).toQ : ℝ) ≤ ((L0427Hi i).toQ : ℝ) := by
  intro i
  have h : (L0427Cq i).toQ ≤ (L0427Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0427Hwlo : ∀ i, ((L0427Cq i).toQ : ℝ) - ((L0427Lo i).toQ : ℝ) ≤ ((L0427Wq i).toQ : ℝ) := by
  intro i
  have h : (L0427Cq i).toQ - (L0427Lo i).toQ ≤ (L0427Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0427Hwhi : ∀ i, ((L0427Hi i).toQ : ℝ) - ((L0427Cq i).toQ : ℝ) ≤ ((L0427Wq i).toQ : ℝ) := by
  intro i
  have h : (L0427Hi i).toQ - (L0427Cq i).toQ ≤ (L0427Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0427Ctx : NLCtx L0427Cert :=
  mkCtx L0427Cert L0427Hlo L0427Hhi L0427Hwlo L0427Hwhi

/-- **The packed terminal accepts `L0427`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0427Term : pCheckTerm L0427W L0427Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0427TermPos : ∀ x ∈ L0427Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0427Ctx) L0427W_le L0427W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0427Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0427Shape pshapes_len)
    L0427Shape hpos hfoldPS L0427Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0427Bank {x : Fin 6 → ℝ} (hx : x ∈ L0427Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0427TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0428 -/

def L0428Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0428Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0428Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0428Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0428Cert : NLICert6 := mkRad2Cert L0428Lo L0428Hi L0428Cq L0428Wq

def L0428W : Fin 6 → PInt := rad2W L0428Cert

theorem L0428W_le : ∀ i, (L0428Cert.wq i).toQ ≤ (L0428W i).toQ := rad2W_le _

theorem L0428W_nonneg : ∀ i, 0 ≤ (L0428Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0428Wq i).toQ := by fin_cases i <;> norm_num [L0428Wq, QR.toQ]
  exact h

theorem L0428Shape : L0428Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0428Hlo : ∀ i, ((L0428Lo i).toQ : ℝ) ≤ ((L0428Cq i).toQ : ℝ) := by
  intro i
  have h : (L0428Lo i).toQ ≤ (L0428Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0428Hhi : ∀ i, ((L0428Cq i).toQ : ℝ) ≤ ((L0428Hi i).toQ : ℝ) := by
  intro i
  have h : (L0428Cq i).toQ ≤ (L0428Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0428Hwlo : ∀ i, ((L0428Cq i).toQ : ℝ) - ((L0428Lo i).toQ : ℝ) ≤ ((L0428Wq i).toQ : ℝ) := by
  intro i
  have h : (L0428Cq i).toQ - (L0428Lo i).toQ ≤ (L0428Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0428Hwhi : ∀ i, ((L0428Hi i).toQ : ℝ) - ((L0428Cq i).toQ : ℝ) ≤ ((L0428Wq i).toQ : ℝ) := by
  intro i
  have h : (L0428Hi i).toQ - (L0428Cq i).toQ ≤ (L0428Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0428Ctx : NLCtx L0428Cert :=
  mkCtx L0428Cert L0428Hlo L0428Hhi L0428Hwlo L0428Hwhi

/-- **The packed terminal accepts `L0428`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0428Term : pCheckTerm L0428W L0428Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0428TermPos : ∀ x ∈ L0428Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0428Ctx) L0428W_le L0428W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0428Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0428Shape pshapes_len)
    L0428Shape hpos hfoldPS L0428Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0428Bank {x : Fin 6 → ℝ} (hx : x ∈ L0428Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0428TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0429 -/

def L0429Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0429Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0429Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0429Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0429Cert : NLICert6 := mkRad2Cert L0429Lo L0429Hi L0429Cq L0429Wq

def L0429W : Fin 6 → PInt := rad2W L0429Cert

theorem L0429W_le : ∀ i, (L0429Cert.wq i).toQ ≤ (L0429W i).toQ := rad2W_le _

theorem L0429W_nonneg : ∀ i, 0 ≤ (L0429Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0429Wq i).toQ := by fin_cases i <;> norm_num [L0429Wq, QR.toQ]
  exact h

theorem L0429Shape : L0429Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0429Hlo : ∀ i, ((L0429Lo i).toQ : ℝ) ≤ ((L0429Cq i).toQ : ℝ) := by
  intro i
  have h : (L0429Lo i).toQ ≤ (L0429Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0429Hhi : ∀ i, ((L0429Cq i).toQ : ℝ) ≤ ((L0429Hi i).toQ : ℝ) := by
  intro i
  have h : (L0429Cq i).toQ ≤ (L0429Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0429Hwlo : ∀ i, ((L0429Cq i).toQ : ℝ) - ((L0429Lo i).toQ : ℝ) ≤ ((L0429Wq i).toQ : ℝ) := by
  intro i
  have h : (L0429Cq i).toQ - (L0429Lo i).toQ ≤ (L0429Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0429Hwhi : ∀ i, ((L0429Hi i).toQ : ℝ) - ((L0429Cq i).toQ : ℝ) ≤ ((L0429Wq i).toQ : ℝ) := by
  intro i
  have h : (L0429Hi i).toQ - (L0429Cq i).toQ ≤ (L0429Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0429Ctx : NLCtx L0429Cert :=
  mkCtx L0429Cert L0429Hlo L0429Hhi L0429Hwlo L0429Hwhi

/-- **The packed terminal accepts `L0429`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0429Term : pCheckTerm L0429W L0429Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0429TermPos : ∀ x ∈ L0429Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0429Ctx) L0429W_le L0429W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0429Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0429Shape pshapes_len)
    L0429Shape hpos hfoldPS L0429Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0429Bank {x : Fin 6 → ℝ} (hx : x ∈ L0429Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0429TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0430 -/

def L0430Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0430Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0430Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0430Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0430Cert : NLICert6 := mkRad2Cert L0430Lo L0430Hi L0430Cq L0430Wq

def L0430W : Fin 6 → PInt := rad2W L0430Cert

theorem L0430W_le : ∀ i, (L0430Cert.wq i).toQ ≤ (L0430W i).toQ := rad2W_le _

theorem L0430W_nonneg : ∀ i, 0 ≤ (L0430Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0430Wq i).toQ := by fin_cases i <;> norm_num [L0430Wq, QR.toQ]
  exact h

theorem L0430Shape : L0430Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0430Hlo : ∀ i, ((L0430Lo i).toQ : ℝ) ≤ ((L0430Cq i).toQ : ℝ) := by
  intro i
  have h : (L0430Lo i).toQ ≤ (L0430Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0430Hhi : ∀ i, ((L0430Cq i).toQ : ℝ) ≤ ((L0430Hi i).toQ : ℝ) := by
  intro i
  have h : (L0430Cq i).toQ ≤ (L0430Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0430Hwlo : ∀ i, ((L0430Cq i).toQ : ℝ) - ((L0430Lo i).toQ : ℝ) ≤ ((L0430Wq i).toQ : ℝ) := by
  intro i
  have h : (L0430Cq i).toQ - (L0430Lo i).toQ ≤ (L0430Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0430Hwhi : ∀ i, ((L0430Hi i).toQ : ℝ) - ((L0430Cq i).toQ : ℝ) ≤ ((L0430Wq i).toQ : ℝ) := by
  intro i
  have h : (L0430Hi i).toQ - (L0430Cq i).toQ ≤ (L0430Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0430Ctx : NLCtx L0430Cert :=
  mkCtx L0430Cert L0430Hlo L0430Hhi L0430Hwlo L0430Hwhi

/-- **The packed terminal accepts `L0430`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0430Term : pCheckTerm L0430W L0430Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0430TermPos : ∀ x ∈ L0430Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0430Ctx) L0430W_le L0430W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0430Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0430Shape pshapes_len)
    L0430Shape hpos hfoldPS L0430Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0430Bank {x : Fin 6 → ℝ} (hx : x ∈ L0430Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0430TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0431 -/

def L0431Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0431Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0431Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0431Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0431Cert : NLICert6 := mkRad2Cert L0431Lo L0431Hi L0431Cq L0431Wq

def L0431W : Fin 6 → PInt := rad2W L0431Cert

theorem L0431W_le : ∀ i, (L0431Cert.wq i).toQ ≤ (L0431W i).toQ := rad2W_le _

theorem L0431W_nonneg : ∀ i, 0 ≤ (L0431Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0431Wq i).toQ := by fin_cases i <;> norm_num [L0431Wq, QR.toQ]
  exact h

theorem L0431Shape : L0431Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0431Hlo : ∀ i, ((L0431Lo i).toQ : ℝ) ≤ ((L0431Cq i).toQ : ℝ) := by
  intro i
  have h : (L0431Lo i).toQ ≤ (L0431Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0431Hhi : ∀ i, ((L0431Cq i).toQ : ℝ) ≤ ((L0431Hi i).toQ : ℝ) := by
  intro i
  have h : (L0431Cq i).toQ ≤ (L0431Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0431Hwlo : ∀ i, ((L0431Cq i).toQ : ℝ) - ((L0431Lo i).toQ : ℝ) ≤ ((L0431Wq i).toQ : ℝ) := by
  intro i
  have h : (L0431Cq i).toQ - (L0431Lo i).toQ ≤ (L0431Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0431Hwhi : ∀ i, ((L0431Hi i).toQ : ℝ) - ((L0431Cq i).toQ : ℝ) ≤ ((L0431Wq i).toQ : ℝ) := by
  intro i
  have h : (L0431Hi i).toQ - (L0431Cq i).toQ ≤ (L0431Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0431Ctx : NLCtx L0431Cert :=
  mkCtx L0431Cert L0431Hlo L0431Hhi L0431Hwlo L0431Hwhi

/-- **The packed terminal accepts `L0431`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0431Term : pCheckTerm L0431W L0431Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0431TermPos : ∀ x ∈ L0431Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0431Ctx) L0431W_le L0431W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0431Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0431Shape pshapes_len)
    L0431Shape hpos hfoldPS L0431Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0431Bank {x : Fin 6 → ℝ} (hx : x ∈ L0431Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0431TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
