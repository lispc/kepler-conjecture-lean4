/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_211 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3376 -/

def L3376Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3376Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3376Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3376Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3376Cert : NLICert6 := mkRad2Cert L3376Lo L3376Hi L3376Cq L3376Wq

def L3376W : Fin 6 → PInt := rad2W L3376Cert

theorem L3376W_le : ∀ i, (L3376Cert.wq i).toQ ≤ (L3376W i).toQ := rad2W_le _

theorem L3376W_nonneg : ∀ i, 0 ≤ (L3376Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3376Wq i).toQ := by fin_cases i <;> norm_num [L3376Wq, QR.toQ]
  exact h

theorem L3376Shape : L3376Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3376Hlo : ∀ i, ((L3376Lo i).toQ : ℝ) ≤ ((L3376Cq i).toQ : ℝ) := by
  intro i
  have h : (L3376Lo i).toQ ≤ (L3376Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3376Hhi : ∀ i, ((L3376Cq i).toQ : ℝ) ≤ ((L3376Hi i).toQ : ℝ) := by
  intro i
  have h : (L3376Cq i).toQ ≤ (L3376Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3376Hwlo : ∀ i, ((L3376Cq i).toQ : ℝ) - ((L3376Lo i).toQ : ℝ) ≤ ((L3376Wq i).toQ : ℝ) := by
  intro i
  have h : (L3376Cq i).toQ - (L3376Lo i).toQ ≤ (L3376Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3376Hwhi : ∀ i, ((L3376Hi i).toQ : ℝ) - ((L3376Cq i).toQ : ℝ) ≤ ((L3376Wq i).toQ : ℝ) := by
  intro i
  have h : (L3376Hi i).toQ - (L3376Cq i).toQ ≤ (L3376Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3376Ctx : NLCtx L3376Cert :=
  mkCtx L3376Cert L3376Hlo L3376Hhi L3376Hwlo L3376Hwhi

/-- **The packed terminal accepts `L3376`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3376Term : pCheckTerm L3376W L3376Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3376TermPos : ∀ x ∈ L3376Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3376Ctx) L3376W_le L3376W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3376Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3376Shape pshapes_len)
    L3376Shape hpos hfoldPS L3376Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3376Bank {x : Fin 6 → ℝ} (hx : x ∈ L3376Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3376TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3377 -/

def L3377Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3377Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3377Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3377Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3377Cert : NLICert6 := mkRad2Cert L3377Lo L3377Hi L3377Cq L3377Wq

def L3377W : Fin 6 → PInt := rad2W L3377Cert

theorem L3377W_le : ∀ i, (L3377Cert.wq i).toQ ≤ (L3377W i).toQ := rad2W_le _

theorem L3377W_nonneg : ∀ i, 0 ≤ (L3377Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3377Wq i).toQ := by fin_cases i <;> norm_num [L3377Wq, QR.toQ]
  exact h

theorem L3377Shape : L3377Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3377Hlo : ∀ i, ((L3377Lo i).toQ : ℝ) ≤ ((L3377Cq i).toQ : ℝ) := by
  intro i
  have h : (L3377Lo i).toQ ≤ (L3377Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3377Hhi : ∀ i, ((L3377Cq i).toQ : ℝ) ≤ ((L3377Hi i).toQ : ℝ) := by
  intro i
  have h : (L3377Cq i).toQ ≤ (L3377Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3377Hwlo : ∀ i, ((L3377Cq i).toQ : ℝ) - ((L3377Lo i).toQ : ℝ) ≤ ((L3377Wq i).toQ : ℝ) := by
  intro i
  have h : (L3377Cq i).toQ - (L3377Lo i).toQ ≤ (L3377Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3377Hwhi : ∀ i, ((L3377Hi i).toQ : ℝ) - ((L3377Cq i).toQ : ℝ) ≤ ((L3377Wq i).toQ : ℝ) := by
  intro i
  have h : (L3377Hi i).toQ - (L3377Cq i).toQ ≤ (L3377Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3377Ctx : NLCtx L3377Cert :=
  mkCtx L3377Cert L3377Hlo L3377Hhi L3377Hwlo L3377Hwhi

/-- **The packed terminal accepts `L3377`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3377Term : pCheckTerm L3377W L3377Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3377TermPos : ∀ x ∈ L3377Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3377Ctx) L3377W_le L3377W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3377Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3377Shape pshapes_len)
    L3377Shape hpos hfoldPS L3377Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3377Bank {x : Fin 6 → ℝ} (hx : x ∈ L3377Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3377TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3378 -/

def L3378Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3378Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3378Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3378Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3378Cert : NLICert6 := mkRad2Cert L3378Lo L3378Hi L3378Cq L3378Wq

def L3378W : Fin 6 → PInt := rad2W L3378Cert

theorem L3378W_le : ∀ i, (L3378Cert.wq i).toQ ≤ (L3378W i).toQ := rad2W_le _

theorem L3378W_nonneg : ∀ i, 0 ≤ (L3378Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3378Wq i).toQ := by fin_cases i <;> norm_num [L3378Wq, QR.toQ]
  exact h

theorem L3378Shape : L3378Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3378Hlo : ∀ i, ((L3378Lo i).toQ : ℝ) ≤ ((L3378Cq i).toQ : ℝ) := by
  intro i
  have h : (L3378Lo i).toQ ≤ (L3378Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3378Hhi : ∀ i, ((L3378Cq i).toQ : ℝ) ≤ ((L3378Hi i).toQ : ℝ) := by
  intro i
  have h : (L3378Cq i).toQ ≤ (L3378Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3378Hwlo : ∀ i, ((L3378Cq i).toQ : ℝ) - ((L3378Lo i).toQ : ℝ) ≤ ((L3378Wq i).toQ : ℝ) := by
  intro i
  have h : (L3378Cq i).toQ - (L3378Lo i).toQ ≤ (L3378Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3378Hwhi : ∀ i, ((L3378Hi i).toQ : ℝ) - ((L3378Cq i).toQ : ℝ) ≤ ((L3378Wq i).toQ : ℝ) := by
  intro i
  have h : (L3378Hi i).toQ - (L3378Cq i).toQ ≤ (L3378Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3378Ctx : NLCtx L3378Cert :=
  mkCtx L3378Cert L3378Hlo L3378Hhi L3378Hwlo L3378Hwhi

/-- **The packed terminal accepts `L3378`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3378Term : pCheckTerm L3378W L3378Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3378TermPos : ∀ x ∈ L3378Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3378Ctx) L3378W_le L3378W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3378Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3378Shape pshapes_len)
    L3378Shape hpos hfoldPS L3378Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3378Bank {x : Fin 6 → ℝ} (hx : x ∈ L3378Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3378TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3379 -/

def L3379Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3379Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3379Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3379Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3379Cert : NLICert6 := mkRad2Cert L3379Lo L3379Hi L3379Cq L3379Wq

def L3379W : Fin 6 → PInt := rad2W L3379Cert

theorem L3379W_le : ∀ i, (L3379Cert.wq i).toQ ≤ (L3379W i).toQ := rad2W_le _

theorem L3379W_nonneg : ∀ i, 0 ≤ (L3379Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3379Wq i).toQ := by fin_cases i <;> norm_num [L3379Wq, QR.toQ]
  exact h

theorem L3379Shape : L3379Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3379Hlo : ∀ i, ((L3379Lo i).toQ : ℝ) ≤ ((L3379Cq i).toQ : ℝ) := by
  intro i
  have h : (L3379Lo i).toQ ≤ (L3379Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3379Hhi : ∀ i, ((L3379Cq i).toQ : ℝ) ≤ ((L3379Hi i).toQ : ℝ) := by
  intro i
  have h : (L3379Cq i).toQ ≤ (L3379Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3379Hwlo : ∀ i, ((L3379Cq i).toQ : ℝ) - ((L3379Lo i).toQ : ℝ) ≤ ((L3379Wq i).toQ : ℝ) := by
  intro i
  have h : (L3379Cq i).toQ - (L3379Lo i).toQ ≤ (L3379Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3379Hwhi : ∀ i, ((L3379Hi i).toQ : ℝ) - ((L3379Cq i).toQ : ℝ) ≤ ((L3379Wq i).toQ : ℝ) := by
  intro i
  have h : (L3379Hi i).toQ - (L3379Cq i).toQ ≤ (L3379Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3379Ctx : NLCtx L3379Cert :=
  mkCtx L3379Cert L3379Hlo L3379Hhi L3379Hwlo L3379Hwhi

/-- **The packed terminal accepts `L3379`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3379Term : pCheckTerm L3379W L3379Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3379TermPos : ∀ x ∈ L3379Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3379Ctx) L3379W_le L3379W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3379Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3379Shape pshapes_len)
    L3379Shape hpos hfoldPS L3379Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3379Bank {x : Fin 6 → ℝ} (hx : x ∈ L3379Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3379TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3380 -/

def L3380Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3380Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3380Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3380Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3380Cert : NLICert6 := mkRad2Cert L3380Lo L3380Hi L3380Cq L3380Wq

def L3380W : Fin 6 → PInt := rad2W L3380Cert

theorem L3380W_le : ∀ i, (L3380Cert.wq i).toQ ≤ (L3380W i).toQ := rad2W_le _

theorem L3380W_nonneg : ∀ i, 0 ≤ (L3380Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3380Wq i).toQ := by fin_cases i <;> norm_num [L3380Wq, QR.toQ]
  exact h

theorem L3380Shape : L3380Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3380Hlo : ∀ i, ((L3380Lo i).toQ : ℝ) ≤ ((L3380Cq i).toQ : ℝ) := by
  intro i
  have h : (L3380Lo i).toQ ≤ (L3380Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3380Hhi : ∀ i, ((L3380Cq i).toQ : ℝ) ≤ ((L3380Hi i).toQ : ℝ) := by
  intro i
  have h : (L3380Cq i).toQ ≤ (L3380Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3380Hwlo : ∀ i, ((L3380Cq i).toQ : ℝ) - ((L3380Lo i).toQ : ℝ) ≤ ((L3380Wq i).toQ : ℝ) := by
  intro i
  have h : (L3380Cq i).toQ - (L3380Lo i).toQ ≤ (L3380Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3380Hwhi : ∀ i, ((L3380Hi i).toQ : ℝ) - ((L3380Cq i).toQ : ℝ) ≤ ((L3380Wq i).toQ : ℝ) := by
  intro i
  have h : (L3380Hi i).toQ - (L3380Cq i).toQ ≤ (L3380Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3380Ctx : NLCtx L3380Cert :=
  mkCtx L3380Cert L3380Hlo L3380Hhi L3380Hwlo L3380Hwhi

/-- **The packed terminal accepts `L3380`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3380Term : pCheckTerm L3380W L3380Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3380TermPos : ∀ x ∈ L3380Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3380Ctx) L3380W_le L3380W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3380Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3380Shape pshapes_len)
    L3380Shape hpos hfoldPS L3380Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3380Bank {x : Fin 6 → ℝ} (hx : x ∈ L3380Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3380TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3381 -/

def L3381Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3381Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3381Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3381Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3381Cert : NLICert6 := mkRad2Cert L3381Lo L3381Hi L3381Cq L3381Wq

def L3381W : Fin 6 → PInt := rad2W L3381Cert

theorem L3381W_le : ∀ i, (L3381Cert.wq i).toQ ≤ (L3381W i).toQ := rad2W_le _

theorem L3381W_nonneg : ∀ i, 0 ≤ (L3381Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3381Wq i).toQ := by fin_cases i <;> norm_num [L3381Wq, QR.toQ]
  exact h

theorem L3381Shape : L3381Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3381Hlo : ∀ i, ((L3381Lo i).toQ : ℝ) ≤ ((L3381Cq i).toQ : ℝ) := by
  intro i
  have h : (L3381Lo i).toQ ≤ (L3381Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3381Hhi : ∀ i, ((L3381Cq i).toQ : ℝ) ≤ ((L3381Hi i).toQ : ℝ) := by
  intro i
  have h : (L3381Cq i).toQ ≤ (L3381Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3381Hwlo : ∀ i, ((L3381Cq i).toQ : ℝ) - ((L3381Lo i).toQ : ℝ) ≤ ((L3381Wq i).toQ : ℝ) := by
  intro i
  have h : (L3381Cq i).toQ - (L3381Lo i).toQ ≤ (L3381Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3381Hwhi : ∀ i, ((L3381Hi i).toQ : ℝ) - ((L3381Cq i).toQ : ℝ) ≤ ((L3381Wq i).toQ : ℝ) := by
  intro i
  have h : (L3381Hi i).toQ - (L3381Cq i).toQ ≤ (L3381Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3381Ctx : NLCtx L3381Cert :=
  mkCtx L3381Cert L3381Hlo L3381Hhi L3381Hwlo L3381Hwhi

/-- **The packed terminal accepts `L3381`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3381Term : pCheckTerm L3381W L3381Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3381TermPos : ∀ x ∈ L3381Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3381Ctx) L3381W_le L3381W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3381Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3381Shape pshapes_len)
    L3381Shape hpos hfoldPS L3381Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3381Bank {x : Fin 6 → ℝ} (hx : x ∈ L3381Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3381TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3382 -/

def L3382Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3382Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3382Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3382Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3382Cert : NLICert6 := mkRad2Cert L3382Lo L3382Hi L3382Cq L3382Wq

def L3382W : Fin 6 → PInt := rad2W L3382Cert

theorem L3382W_le : ∀ i, (L3382Cert.wq i).toQ ≤ (L3382W i).toQ := rad2W_le _

theorem L3382W_nonneg : ∀ i, 0 ≤ (L3382Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3382Wq i).toQ := by fin_cases i <;> norm_num [L3382Wq, QR.toQ]
  exact h

theorem L3382Shape : L3382Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3382Hlo : ∀ i, ((L3382Lo i).toQ : ℝ) ≤ ((L3382Cq i).toQ : ℝ) := by
  intro i
  have h : (L3382Lo i).toQ ≤ (L3382Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3382Hhi : ∀ i, ((L3382Cq i).toQ : ℝ) ≤ ((L3382Hi i).toQ : ℝ) := by
  intro i
  have h : (L3382Cq i).toQ ≤ (L3382Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3382Hwlo : ∀ i, ((L3382Cq i).toQ : ℝ) - ((L3382Lo i).toQ : ℝ) ≤ ((L3382Wq i).toQ : ℝ) := by
  intro i
  have h : (L3382Cq i).toQ - (L3382Lo i).toQ ≤ (L3382Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3382Hwhi : ∀ i, ((L3382Hi i).toQ : ℝ) - ((L3382Cq i).toQ : ℝ) ≤ ((L3382Wq i).toQ : ℝ) := by
  intro i
  have h : (L3382Hi i).toQ - (L3382Cq i).toQ ≤ (L3382Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3382Ctx : NLCtx L3382Cert :=
  mkCtx L3382Cert L3382Hlo L3382Hhi L3382Hwlo L3382Hwhi

/-- **The packed terminal accepts `L3382`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3382Term : pCheckTerm L3382W L3382Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3382TermPos : ∀ x ∈ L3382Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3382Ctx) L3382W_le L3382W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3382Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3382Shape pshapes_len)
    L3382Shape hpos hfoldPS L3382Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3382Bank {x : Fin 6 → ℝ} (hx : x ∈ L3382Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3382TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3383 -/

def L3383Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3383Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3383Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3383Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3383Cert : NLICert6 := mkRad2Cert L3383Lo L3383Hi L3383Cq L3383Wq

def L3383W : Fin 6 → PInt := rad2W L3383Cert

theorem L3383W_le : ∀ i, (L3383Cert.wq i).toQ ≤ (L3383W i).toQ := rad2W_le _

theorem L3383W_nonneg : ∀ i, 0 ≤ (L3383Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3383Wq i).toQ := by fin_cases i <;> norm_num [L3383Wq, QR.toQ]
  exact h

theorem L3383Shape : L3383Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3383Hlo : ∀ i, ((L3383Lo i).toQ : ℝ) ≤ ((L3383Cq i).toQ : ℝ) := by
  intro i
  have h : (L3383Lo i).toQ ≤ (L3383Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3383Hhi : ∀ i, ((L3383Cq i).toQ : ℝ) ≤ ((L3383Hi i).toQ : ℝ) := by
  intro i
  have h : (L3383Cq i).toQ ≤ (L3383Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3383Hwlo : ∀ i, ((L3383Cq i).toQ : ℝ) - ((L3383Lo i).toQ : ℝ) ≤ ((L3383Wq i).toQ : ℝ) := by
  intro i
  have h : (L3383Cq i).toQ - (L3383Lo i).toQ ≤ (L3383Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3383Hwhi : ∀ i, ((L3383Hi i).toQ : ℝ) - ((L3383Cq i).toQ : ℝ) ≤ ((L3383Wq i).toQ : ℝ) := by
  intro i
  have h : (L3383Hi i).toQ - (L3383Cq i).toQ ≤ (L3383Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3383Ctx : NLCtx L3383Cert :=
  mkCtx L3383Cert L3383Hlo L3383Hhi L3383Hwlo L3383Hwhi

/-- **The packed terminal accepts `L3383`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3383Term : pCheckTerm L3383W L3383Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3383TermPos : ∀ x ∈ L3383Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3383Ctx) L3383W_le L3383W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3383Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3383Shape pshapes_len)
    L3383Shape hpos hfoldPS L3383Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3383Bank {x : Fin 6 → ℝ} (hx : x ∈ L3383Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3383TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3384 -/

def L3384Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3384Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3384Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(202897 : Int), 99999⟩]
def L3384Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3384Cert : NLICert6 := mkRad2Cert L3384Lo L3384Hi L3384Cq L3384Wq

def L3384W : Fin 6 → PInt := rad2W L3384Cert

theorem L3384W_le : ∀ i, (L3384Cert.wq i).toQ ≤ (L3384W i).toQ := rad2W_le _

theorem L3384W_nonneg : ∀ i, 0 ≤ (L3384Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3384Wq i).toQ := by fin_cases i <;> norm_num [L3384Wq, QR.toQ]
  exact h

theorem L3384Shape : L3384Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3384Hlo : ∀ i, ((L3384Lo i).toQ : ℝ) ≤ ((L3384Cq i).toQ : ℝ) := by
  intro i
  have h : (L3384Lo i).toQ ≤ (L3384Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3384Hhi : ∀ i, ((L3384Cq i).toQ : ℝ) ≤ ((L3384Hi i).toQ : ℝ) := by
  intro i
  have h : (L3384Cq i).toQ ≤ (L3384Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3384Hwlo : ∀ i, ((L3384Cq i).toQ : ℝ) - ((L3384Lo i).toQ : ℝ) ≤ ((L3384Wq i).toQ : ℝ) := by
  intro i
  have h : (L3384Cq i).toQ - (L3384Lo i).toQ ≤ (L3384Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3384Hwhi : ∀ i, ((L3384Hi i).toQ : ℝ) - ((L3384Cq i).toQ : ℝ) ≤ ((L3384Wq i).toQ : ℝ) := by
  intro i
  have h : (L3384Hi i).toQ - (L3384Cq i).toQ ≤ (L3384Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3384Ctx : NLCtx L3384Cert :=
  mkCtx L3384Cert L3384Hlo L3384Hhi L3384Hwlo L3384Hwhi

/-- **The packed terminal accepts `L3384`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3384Term : pCheckTerm L3384W L3384Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3384TermPos : ∀ x ∈ L3384Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3384Ctx) L3384W_le L3384W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3384Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3384Shape pshapes_len)
    L3384Shape hpos hfoldPS L3384Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3384Bank {x : Fin 6 → ℝ} (hx : x ∈ L3384Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3384TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3385 -/

def L3385Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3385Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3385Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(208691 : Int), 99999⟩]
def L3385Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3385Cert : NLICert6 := mkRad2Cert L3385Lo L3385Hi L3385Cq L3385Wq

def L3385W : Fin 6 → PInt := rad2W L3385Cert

theorem L3385W_le : ∀ i, (L3385Cert.wq i).toQ ≤ (L3385W i).toQ := rad2W_le _

theorem L3385W_nonneg : ∀ i, 0 ≤ (L3385Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3385Wq i).toQ := by fin_cases i <;> norm_num [L3385Wq, QR.toQ]
  exact h

theorem L3385Shape : L3385Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3385Hlo : ∀ i, ((L3385Lo i).toQ : ℝ) ≤ ((L3385Cq i).toQ : ℝ) := by
  intro i
  have h : (L3385Lo i).toQ ≤ (L3385Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3385Hhi : ∀ i, ((L3385Cq i).toQ : ℝ) ≤ ((L3385Hi i).toQ : ℝ) := by
  intro i
  have h : (L3385Cq i).toQ ≤ (L3385Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3385Hwlo : ∀ i, ((L3385Cq i).toQ : ℝ) - ((L3385Lo i).toQ : ℝ) ≤ ((L3385Wq i).toQ : ℝ) := by
  intro i
  have h : (L3385Cq i).toQ - (L3385Lo i).toQ ≤ (L3385Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3385Hwhi : ∀ i, ((L3385Hi i).toQ : ℝ) - ((L3385Cq i).toQ : ℝ) ≤ ((L3385Wq i).toQ : ℝ) := by
  intro i
  have h : (L3385Hi i).toQ - (L3385Cq i).toQ ≤ (L3385Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3385Ctx : NLCtx L3385Cert :=
  mkCtx L3385Cert L3385Hlo L3385Hhi L3385Hwlo L3385Hwhi

/-- **The packed terminal accepts `L3385`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3385Term : pCheckTerm L3385W L3385Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3385TermPos : ∀ x ∈ L3385Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3385Ctx) L3385W_le L3385W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3385Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3385Shape pshapes_len)
    L3385Shape hpos hfoldPS L3385Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3385Bank {x : Fin 6 → ℝ} (hx : x ∈ L3385Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3385TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3386 -/

def L3386Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3386Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3386Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(202897 : Int), 99999⟩]
def L3386Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3386Cert : NLICert6 := mkRad2Cert L3386Lo L3386Hi L3386Cq L3386Wq

def L3386W : Fin 6 → PInt := rad2W L3386Cert

theorem L3386W_le : ∀ i, (L3386Cert.wq i).toQ ≤ (L3386W i).toQ := rad2W_le _

theorem L3386W_nonneg : ∀ i, 0 ≤ (L3386Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3386Wq i).toQ := by fin_cases i <;> norm_num [L3386Wq, QR.toQ]
  exact h

theorem L3386Shape : L3386Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3386Hlo : ∀ i, ((L3386Lo i).toQ : ℝ) ≤ ((L3386Cq i).toQ : ℝ) := by
  intro i
  have h : (L3386Lo i).toQ ≤ (L3386Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3386Hhi : ∀ i, ((L3386Cq i).toQ : ℝ) ≤ ((L3386Hi i).toQ : ℝ) := by
  intro i
  have h : (L3386Cq i).toQ ≤ (L3386Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3386Hwlo : ∀ i, ((L3386Cq i).toQ : ℝ) - ((L3386Lo i).toQ : ℝ) ≤ ((L3386Wq i).toQ : ℝ) := by
  intro i
  have h : (L3386Cq i).toQ - (L3386Lo i).toQ ≤ (L3386Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3386Hwhi : ∀ i, ((L3386Hi i).toQ : ℝ) - ((L3386Cq i).toQ : ℝ) ≤ ((L3386Wq i).toQ : ℝ) := by
  intro i
  have h : (L3386Hi i).toQ - (L3386Cq i).toQ ≤ (L3386Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3386Ctx : NLCtx L3386Cert :=
  mkCtx L3386Cert L3386Hlo L3386Hhi L3386Hwlo L3386Hwhi

/-- **The packed terminal accepts `L3386`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3386Term : pCheckTerm L3386W L3386Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3386TermPos : ∀ x ∈ L3386Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3386Ctx) L3386W_le L3386W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3386Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3386Shape pshapes_len)
    L3386Shape hpos hfoldPS L3386Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3386Bank {x : Fin 6 → ℝ} (hx : x ∈ L3386Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3386TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3387 -/

def L3387Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3387Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3387Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(208691 : Int), 99999⟩]
def L3387Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3387Cert : NLICert6 := mkRad2Cert L3387Lo L3387Hi L3387Cq L3387Wq

def L3387W : Fin 6 → PInt := rad2W L3387Cert

theorem L3387W_le : ∀ i, (L3387Cert.wq i).toQ ≤ (L3387W i).toQ := rad2W_le _

theorem L3387W_nonneg : ∀ i, 0 ≤ (L3387Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3387Wq i).toQ := by fin_cases i <;> norm_num [L3387Wq, QR.toQ]
  exact h

theorem L3387Shape : L3387Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3387Hlo : ∀ i, ((L3387Lo i).toQ : ℝ) ≤ ((L3387Cq i).toQ : ℝ) := by
  intro i
  have h : (L3387Lo i).toQ ≤ (L3387Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3387Hhi : ∀ i, ((L3387Cq i).toQ : ℝ) ≤ ((L3387Hi i).toQ : ℝ) := by
  intro i
  have h : (L3387Cq i).toQ ≤ (L3387Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3387Hwlo : ∀ i, ((L3387Cq i).toQ : ℝ) - ((L3387Lo i).toQ : ℝ) ≤ ((L3387Wq i).toQ : ℝ) := by
  intro i
  have h : (L3387Cq i).toQ - (L3387Lo i).toQ ≤ (L3387Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3387Hwhi : ∀ i, ((L3387Hi i).toQ : ℝ) - ((L3387Cq i).toQ : ℝ) ≤ ((L3387Wq i).toQ : ℝ) := by
  intro i
  have h : (L3387Hi i).toQ - (L3387Cq i).toQ ≤ (L3387Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3387Ctx : NLCtx L3387Cert :=
  mkCtx L3387Cert L3387Hlo L3387Hhi L3387Hwlo L3387Hwhi

/-- **The packed terminal accepts `L3387`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3387Term : pCheckTerm L3387W L3387Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3387TermPos : ∀ x ∈ L3387Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3387Ctx) L3387W_le L3387W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3387Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3387Shape pshapes_len)
    L3387Shape hpos hfoldPS L3387Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3387Bank {x : Fin 6 → ℝ} (hx : x ∈ L3387Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3387TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3388 -/

def L3388Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3388Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3388Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3388Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3388Cert : NLICert6 := mkRad2Cert L3388Lo L3388Hi L3388Cq L3388Wq

def L3388W : Fin 6 → PInt := rad2W L3388Cert

theorem L3388W_le : ∀ i, (L3388Cert.wq i).toQ ≤ (L3388W i).toQ := rad2W_le _

theorem L3388W_nonneg : ∀ i, 0 ≤ (L3388Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3388Wq i).toQ := by fin_cases i <;> norm_num [L3388Wq, QR.toQ]
  exact h

theorem L3388Shape : L3388Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3388Hlo : ∀ i, ((L3388Lo i).toQ : ℝ) ≤ ((L3388Cq i).toQ : ℝ) := by
  intro i
  have h : (L3388Lo i).toQ ≤ (L3388Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3388Hhi : ∀ i, ((L3388Cq i).toQ : ℝ) ≤ ((L3388Hi i).toQ : ℝ) := by
  intro i
  have h : (L3388Cq i).toQ ≤ (L3388Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3388Hwlo : ∀ i, ((L3388Cq i).toQ : ℝ) - ((L3388Lo i).toQ : ℝ) ≤ ((L3388Wq i).toQ : ℝ) := by
  intro i
  have h : (L3388Cq i).toQ - (L3388Lo i).toQ ≤ (L3388Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3388Hwhi : ∀ i, ((L3388Hi i).toQ : ℝ) - ((L3388Cq i).toQ : ℝ) ≤ ((L3388Wq i).toQ : ℝ) := by
  intro i
  have h : (L3388Hi i).toQ - (L3388Cq i).toQ ≤ (L3388Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3388Ctx : NLCtx L3388Cert :=
  mkCtx L3388Cert L3388Hlo L3388Hhi L3388Hwlo L3388Hwhi

/-- **The packed terminal accepts `L3388`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3388Term : pCheckTerm L3388W L3388Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3388TermPos : ∀ x ∈ L3388Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3388Ctx) L3388W_le L3388W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3388Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3388Shape pshapes_len)
    L3388Shape hpos hfoldPS L3388Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3388Bank {x : Fin 6 → ℝ} (hx : x ∈ L3388Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3388TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3389 -/

def L3389Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3389Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3389Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3389Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3389Cert : NLICert6 := mkRad2Cert L3389Lo L3389Hi L3389Cq L3389Wq

def L3389W : Fin 6 → PInt := rad2W L3389Cert

theorem L3389W_le : ∀ i, (L3389Cert.wq i).toQ ≤ (L3389W i).toQ := rad2W_le _

theorem L3389W_nonneg : ∀ i, 0 ≤ (L3389Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3389Wq i).toQ := by fin_cases i <;> norm_num [L3389Wq, QR.toQ]
  exact h

theorem L3389Shape : L3389Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3389Hlo : ∀ i, ((L3389Lo i).toQ : ℝ) ≤ ((L3389Cq i).toQ : ℝ) := by
  intro i
  have h : (L3389Lo i).toQ ≤ (L3389Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3389Hhi : ∀ i, ((L3389Cq i).toQ : ℝ) ≤ ((L3389Hi i).toQ : ℝ) := by
  intro i
  have h : (L3389Cq i).toQ ≤ (L3389Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3389Hwlo : ∀ i, ((L3389Cq i).toQ : ℝ) - ((L3389Lo i).toQ : ℝ) ≤ ((L3389Wq i).toQ : ℝ) := by
  intro i
  have h : (L3389Cq i).toQ - (L3389Lo i).toQ ≤ (L3389Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3389Hwhi : ∀ i, ((L3389Hi i).toQ : ℝ) - ((L3389Cq i).toQ : ℝ) ≤ ((L3389Wq i).toQ : ℝ) := by
  intro i
  have h : (L3389Hi i).toQ - (L3389Cq i).toQ ≤ (L3389Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3389Ctx : NLCtx L3389Cert :=
  mkCtx L3389Cert L3389Hlo L3389Hhi L3389Hwlo L3389Hwhi

/-- **The packed terminal accepts `L3389`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3389Term : pCheckTerm L3389W L3389Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3389TermPos : ∀ x ∈ L3389Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3389Ctx) L3389W_le L3389W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3389Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3389Shape pshapes_len)
    L3389Shape hpos hfoldPS L3389Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3389Bank {x : Fin 6 → ℝ} (hx : x ∈ L3389Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3389TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3390 -/

def L3390Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3390Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3390Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3390Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3390Cert : NLICert6 := mkRad2Cert L3390Lo L3390Hi L3390Cq L3390Wq

def L3390W : Fin 6 → PInt := rad2W L3390Cert

theorem L3390W_le : ∀ i, (L3390Cert.wq i).toQ ≤ (L3390W i).toQ := rad2W_le _

theorem L3390W_nonneg : ∀ i, 0 ≤ (L3390Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3390Wq i).toQ := by fin_cases i <;> norm_num [L3390Wq, QR.toQ]
  exact h

theorem L3390Shape : L3390Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3390Hlo : ∀ i, ((L3390Lo i).toQ : ℝ) ≤ ((L3390Cq i).toQ : ℝ) := by
  intro i
  have h : (L3390Lo i).toQ ≤ (L3390Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3390Hhi : ∀ i, ((L3390Cq i).toQ : ℝ) ≤ ((L3390Hi i).toQ : ℝ) := by
  intro i
  have h : (L3390Cq i).toQ ≤ (L3390Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3390Hwlo : ∀ i, ((L3390Cq i).toQ : ℝ) - ((L3390Lo i).toQ : ℝ) ≤ ((L3390Wq i).toQ : ℝ) := by
  intro i
  have h : (L3390Cq i).toQ - (L3390Lo i).toQ ≤ (L3390Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3390Hwhi : ∀ i, ((L3390Hi i).toQ : ℝ) - ((L3390Cq i).toQ : ℝ) ≤ ((L3390Wq i).toQ : ℝ) := by
  intro i
  have h : (L3390Hi i).toQ - (L3390Cq i).toQ ≤ (L3390Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3390Ctx : NLCtx L3390Cert :=
  mkCtx L3390Cert L3390Hlo L3390Hhi L3390Hwlo L3390Hwhi

/-- **The packed terminal accepts `L3390`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3390Term : pCheckTerm L3390W L3390Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3390TermPos : ∀ x ∈ L3390Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3390Ctx) L3390W_le L3390W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3390Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3390Shape pshapes_len)
    L3390Shape hpos hfoldPS L3390Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3390Bank {x : Fin 6 → ℝ} (hx : x ∈ L3390Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3390TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3391 -/

def L3391Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3391Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3391Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3391Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3391Cert : NLICert6 := mkRad2Cert L3391Lo L3391Hi L3391Cq L3391Wq

def L3391W : Fin 6 → PInt := rad2W L3391Cert

theorem L3391W_le : ∀ i, (L3391Cert.wq i).toQ ≤ (L3391W i).toQ := rad2W_le _

theorem L3391W_nonneg : ∀ i, 0 ≤ (L3391Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3391Wq i).toQ := by fin_cases i <;> norm_num [L3391Wq, QR.toQ]
  exact h

theorem L3391Shape : L3391Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3391Hlo : ∀ i, ((L3391Lo i).toQ : ℝ) ≤ ((L3391Cq i).toQ : ℝ) := by
  intro i
  have h : (L3391Lo i).toQ ≤ (L3391Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3391Hhi : ∀ i, ((L3391Cq i).toQ : ℝ) ≤ ((L3391Hi i).toQ : ℝ) := by
  intro i
  have h : (L3391Cq i).toQ ≤ (L3391Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3391Hwlo : ∀ i, ((L3391Cq i).toQ : ℝ) - ((L3391Lo i).toQ : ℝ) ≤ ((L3391Wq i).toQ : ℝ) := by
  intro i
  have h : (L3391Cq i).toQ - (L3391Lo i).toQ ≤ (L3391Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3391Hwhi : ∀ i, ((L3391Hi i).toQ : ℝ) - ((L3391Cq i).toQ : ℝ) ≤ ((L3391Wq i).toQ : ℝ) := by
  intro i
  have h : (L3391Hi i).toQ - (L3391Cq i).toQ ≤ (L3391Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3391Ctx : NLCtx L3391Cert :=
  mkCtx L3391Cert L3391Hlo L3391Hhi L3391Hwlo L3391Hwhi

/-- **The packed terminal accepts `L3391`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3391Term : pCheckTerm L3391W L3391Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3391TermPos : ∀ x ∈ L3391Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3391Ctx) L3391W_le L3391W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3391Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3391Shape pshapes_len)
    L3391Shape hpos hfoldPS L3391Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3391Bank {x : Fin 6 → ℝ} (hx : x ∈ L3391Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3391TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
