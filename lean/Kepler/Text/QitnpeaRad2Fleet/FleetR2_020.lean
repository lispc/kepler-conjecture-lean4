/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_020 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0320 -/

def L0320Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0320Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0320Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0320Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0320Cert : NLICert6 := mkRad2Cert L0320Lo L0320Hi L0320Cq L0320Wq

def L0320W : Fin 6 → PInt := rad2W L0320Cert

theorem L0320W_le : ∀ i, (L0320Cert.wq i).toQ ≤ (L0320W i).toQ := rad2W_le _

theorem L0320W_nonneg : ∀ i, 0 ≤ (L0320Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0320Wq i).toQ := by fin_cases i <;> norm_num [L0320Wq, QR.toQ]
  exact h

theorem L0320Shape : L0320Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0320Hlo : ∀ i, ((L0320Lo i).toQ : ℝ) ≤ ((L0320Cq i).toQ : ℝ) := by
  intro i
  have h : (L0320Lo i).toQ ≤ (L0320Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0320Hhi : ∀ i, ((L0320Cq i).toQ : ℝ) ≤ ((L0320Hi i).toQ : ℝ) := by
  intro i
  have h : (L0320Cq i).toQ ≤ (L0320Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0320Hwlo : ∀ i, ((L0320Cq i).toQ : ℝ) - ((L0320Lo i).toQ : ℝ) ≤ ((L0320Wq i).toQ : ℝ) := by
  intro i
  have h : (L0320Cq i).toQ - (L0320Lo i).toQ ≤ (L0320Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0320Hwhi : ∀ i, ((L0320Hi i).toQ : ℝ) - ((L0320Cq i).toQ : ℝ) ≤ ((L0320Wq i).toQ : ℝ) := by
  intro i
  have h : (L0320Hi i).toQ - (L0320Cq i).toQ ≤ (L0320Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0320Ctx : NLCtx L0320Cert :=
  mkCtx L0320Cert L0320Hlo L0320Hhi L0320Hwlo L0320Hwhi

/-- **The packed terminal accepts `L0320`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0320Term : pCheckTerm L0320W L0320Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0320TermPos : ∀ x ∈ L0320Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0320Ctx) L0320W_le L0320W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0320Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0320Shape pshapes_len)
    L0320Shape hpos hfoldPS L0320Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0320Bank {x : Fin 6 → ℝ} (hx : x ∈ L0320Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0320TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0321 -/

def L0321Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0321Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0321Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0321Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0321Cert : NLICert6 := mkRad2Cert L0321Lo L0321Hi L0321Cq L0321Wq

def L0321W : Fin 6 → PInt := rad2W L0321Cert

theorem L0321W_le : ∀ i, (L0321Cert.wq i).toQ ≤ (L0321W i).toQ := rad2W_le _

theorem L0321W_nonneg : ∀ i, 0 ≤ (L0321Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0321Wq i).toQ := by fin_cases i <;> norm_num [L0321Wq, QR.toQ]
  exact h

theorem L0321Shape : L0321Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0321Hlo : ∀ i, ((L0321Lo i).toQ : ℝ) ≤ ((L0321Cq i).toQ : ℝ) := by
  intro i
  have h : (L0321Lo i).toQ ≤ (L0321Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0321Hhi : ∀ i, ((L0321Cq i).toQ : ℝ) ≤ ((L0321Hi i).toQ : ℝ) := by
  intro i
  have h : (L0321Cq i).toQ ≤ (L0321Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0321Hwlo : ∀ i, ((L0321Cq i).toQ : ℝ) - ((L0321Lo i).toQ : ℝ) ≤ ((L0321Wq i).toQ : ℝ) := by
  intro i
  have h : (L0321Cq i).toQ - (L0321Lo i).toQ ≤ (L0321Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0321Hwhi : ∀ i, ((L0321Hi i).toQ : ℝ) - ((L0321Cq i).toQ : ℝ) ≤ ((L0321Wq i).toQ : ℝ) := by
  intro i
  have h : (L0321Hi i).toQ - (L0321Cq i).toQ ≤ (L0321Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0321Ctx : NLCtx L0321Cert :=
  mkCtx L0321Cert L0321Hlo L0321Hhi L0321Hwlo L0321Hwhi

/-- **The packed terminal accepts `L0321`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0321Term : pCheckTerm L0321W L0321Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0321TermPos : ∀ x ∈ L0321Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0321Ctx) L0321W_le L0321W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0321Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0321Shape pshapes_len)
    L0321Shape hpos hfoldPS L0321Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0321Bank {x : Fin 6 → ℝ} (hx : x ∈ L0321Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0321TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0322 -/

def L0322Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0322Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0322Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0322Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0322Cert : NLICert6 := mkRad2Cert L0322Lo L0322Hi L0322Cq L0322Wq

def L0322W : Fin 6 → PInt := rad2W L0322Cert

theorem L0322W_le : ∀ i, (L0322Cert.wq i).toQ ≤ (L0322W i).toQ := rad2W_le _

theorem L0322W_nonneg : ∀ i, 0 ≤ (L0322Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0322Wq i).toQ := by fin_cases i <;> norm_num [L0322Wq, QR.toQ]
  exact h

theorem L0322Shape : L0322Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0322Hlo : ∀ i, ((L0322Lo i).toQ : ℝ) ≤ ((L0322Cq i).toQ : ℝ) := by
  intro i
  have h : (L0322Lo i).toQ ≤ (L0322Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0322Hhi : ∀ i, ((L0322Cq i).toQ : ℝ) ≤ ((L0322Hi i).toQ : ℝ) := by
  intro i
  have h : (L0322Cq i).toQ ≤ (L0322Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0322Hwlo : ∀ i, ((L0322Cq i).toQ : ℝ) - ((L0322Lo i).toQ : ℝ) ≤ ((L0322Wq i).toQ : ℝ) := by
  intro i
  have h : (L0322Cq i).toQ - (L0322Lo i).toQ ≤ (L0322Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0322Hwhi : ∀ i, ((L0322Hi i).toQ : ℝ) - ((L0322Cq i).toQ : ℝ) ≤ ((L0322Wq i).toQ : ℝ) := by
  intro i
  have h : (L0322Hi i).toQ - (L0322Cq i).toQ ≤ (L0322Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0322Ctx : NLCtx L0322Cert :=
  mkCtx L0322Cert L0322Hlo L0322Hhi L0322Hwlo L0322Hwhi

/-- **The packed terminal accepts `L0322`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0322Term : pCheckTerm L0322W L0322Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0322TermPos : ∀ x ∈ L0322Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0322Ctx) L0322W_le L0322W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0322Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0322Shape pshapes_len)
    L0322Shape hpos hfoldPS L0322Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0322Bank {x : Fin 6 → ℝ} (hx : x ∈ L0322Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0322TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0323 -/

def L0323Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0323Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0323Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0323Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0323Cert : NLICert6 := mkRad2Cert L0323Lo L0323Hi L0323Cq L0323Wq

def L0323W : Fin 6 → PInt := rad2W L0323Cert

theorem L0323W_le : ∀ i, (L0323Cert.wq i).toQ ≤ (L0323W i).toQ := rad2W_le _

theorem L0323W_nonneg : ∀ i, 0 ≤ (L0323Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0323Wq i).toQ := by fin_cases i <;> norm_num [L0323Wq, QR.toQ]
  exact h

theorem L0323Shape : L0323Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0323Hlo : ∀ i, ((L0323Lo i).toQ : ℝ) ≤ ((L0323Cq i).toQ : ℝ) := by
  intro i
  have h : (L0323Lo i).toQ ≤ (L0323Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0323Hhi : ∀ i, ((L0323Cq i).toQ : ℝ) ≤ ((L0323Hi i).toQ : ℝ) := by
  intro i
  have h : (L0323Cq i).toQ ≤ (L0323Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0323Hwlo : ∀ i, ((L0323Cq i).toQ : ℝ) - ((L0323Lo i).toQ : ℝ) ≤ ((L0323Wq i).toQ : ℝ) := by
  intro i
  have h : (L0323Cq i).toQ - (L0323Lo i).toQ ≤ (L0323Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0323Hwhi : ∀ i, ((L0323Hi i).toQ : ℝ) - ((L0323Cq i).toQ : ℝ) ≤ ((L0323Wq i).toQ : ℝ) := by
  intro i
  have h : (L0323Hi i).toQ - (L0323Cq i).toQ ≤ (L0323Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0323Ctx : NLCtx L0323Cert :=
  mkCtx L0323Cert L0323Hlo L0323Hhi L0323Hwlo L0323Hwhi

/-- **The packed terminal accepts `L0323`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0323Term : pCheckTerm L0323W L0323Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0323TermPos : ∀ x ∈ L0323Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0323Ctx) L0323W_le L0323W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0323Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0323Shape pshapes_len)
    L0323Shape hpos hfoldPS L0323Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0323Bank {x : Fin 6 → ℝ} (hx : x ∈ L0323Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0323TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0324 -/

def L0324Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0324Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0324Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0324Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0324Cert : NLICert6 := mkRad2Cert L0324Lo L0324Hi L0324Cq L0324Wq

def L0324W : Fin 6 → PInt := rad2W L0324Cert

theorem L0324W_le : ∀ i, (L0324Cert.wq i).toQ ≤ (L0324W i).toQ := rad2W_le _

theorem L0324W_nonneg : ∀ i, 0 ≤ (L0324Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0324Wq i).toQ := by fin_cases i <;> norm_num [L0324Wq, QR.toQ]
  exact h

theorem L0324Shape : L0324Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0324Hlo : ∀ i, ((L0324Lo i).toQ : ℝ) ≤ ((L0324Cq i).toQ : ℝ) := by
  intro i
  have h : (L0324Lo i).toQ ≤ (L0324Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0324Hhi : ∀ i, ((L0324Cq i).toQ : ℝ) ≤ ((L0324Hi i).toQ : ℝ) := by
  intro i
  have h : (L0324Cq i).toQ ≤ (L0324Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0324Hwlo : ∀ i, ((L0324Cq i).toQ : ℝ) - ((L0324Lo i).toQ : ℝ) ≤ ((L0324Wq i).toQ : ℝ) := by
  intro i
  have h : (L0324Cq i).toQ - (L0324Lo i).toQ ≤ (L0324Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0324Hwhi : ∀ i, ((L0324Hi i).toQ : ℝ) - ((L0324Cq i).toQ : ℝ) ≤ ((L0324Wq i).toQ : ℝ) := by
  intro i
  have h : (L0324Hi i).toQ - (L0324Cq i).toQ ≤ (L0324Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0324Ctx : NLCtx L0324Cert :=
  mkCtx L0324Cert L0324Hlo L0324Hhi L0324Hwlo L0324Hwhi

/-- **The packed terminal accepts `L0324`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0324Term : pCheckTerm L0324W L0324Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0324TermPos : ∀ x ∈ L0324Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0324Ctx) L0324W_le L0324W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0324Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0324Shape pshapes_len)
    L0324Shape hpos hfoldPS L0324Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0324Bank {x : Fin 6 → ℝ} (hx : x ∈ L0324Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0324TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0325 -/

def L0325Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0325Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0325Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0325Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0325Cert : NLICert6 := mkRad2Cert L0325Lo L0325Hi L0325Cq L0325Wq

def L0325W : Fin 6 → PInt := rad2W L0325Cert

theorem L0325W_le : ∀ i, (L0325Cert.wq i).toQ ≤ (L0325W i).toQ := rad2W_le _

theorem L0325W_nonneg : ∀ i, 0 ≤ (L0325Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0325Wq i).toQ := by fin_cases i <;> norm_num [L0325Wq, QR.toQ]
  exact h

theorem L0325Shape : L0325Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0325Hlo : ∀ i, ((L0325Lo i).toQ : ℝ) ≤ ((L0325Cq i).toQ : ℝ) := by
  intro i
  have h : (L0325Lo i).toQ ≤ (L0325Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0325Hhi : ∀ i, ((L0325Cq i).toQ : ℝ) ≤ ((L0325Hi i).toQ : ℝ) := by
  intro i
  have h : (L0325Cq i).toQ ≤ (L0325Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0325Hwlo : ∀ i, ((L0325Cq i).toQ : ℝ) - ((L0325Lo i).toQ : ℝ) ≤ ((L0325Wq i).toQ : ℝ) := by
  intro i
  have h : (L0325Cq i).toQ - (L0325Lo i).toQ ≤ (L0325Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0325Hwhi : ∀ i, ((L0325Hi i).toQ : ℝ) - ((L0325Cq i).toQ : ℝ) ≤ ((L0325Wq i).toQ : ℝ) := by
  intro i
  have h : (L0325Hi i).toQ - (L0325Cq i).toQ ≤ (L0325Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0325Ctx : NLCtx L0325Cert :=
  mkCtx L0325Cert L0325Hlo L0325Hhi L0325Hwlo L0325Hwhi

/-- **The packed terminal accepts `L0325`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0325Term : pCheckTerm L0325W L0325Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0325TermPos : ∀ x ∈ L0325Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0325Ctx) L0325W_le L0325W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0325Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0325Shape pshapes_len)
    L0325Shape hpos hfoldPS L0325Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0325Bank {x : Fin 6 → ℝ} (hx : x ∈ L0325Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0325TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0326 -/

def L0326Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0326Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0326Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0326Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0326Cert : NLICert6 := mkRad2Cert L0326Lo L0326Hi L0326Cq L0326Wq

def L0326W : Fin 6 → PInt := rad2W L0326Cert

theorem L0326W_le : ∀ i, (L0326Cert.wq i).toQ ≤ (L0326W i).toQ := rad2W_le _

theorem L0326W_nonneg : ∀ i, 0 ≤ (L0326Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0326Wq i).toQ := by fin_cases i <;> norm_num [L0326Wq, QR.toQ]
  exact h

theorem L0326Shape : L0326Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0326Hlo : ∀ i, ((L0326Lo i).toQ : ℝ) ≤ ((L0326Cq i).toQ : ℝ) := by
  intro i
  have h : (L0326Lo i).toQ ≤ (L0326Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0326Hhi : ∀ i, ((L0326Cq i).toQ : ℝ) ≤ ((L0326Hi i).toQ : ℝ) := by
  intro i
  have h : (L0326Cq i).toQ ≤ (L0326Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0326Hwlo : ∀ i, ((L0326Cq i).toQ : ℝ) - ((L0326Lo i).toQ : ℝ) ≤ ((L0326Wq i).toQ : ℝ) := by
  intro i
  have h : (L0326Cq i).toQ - (L0326Lo i).toQ ≤ (L0326Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0326Hwhi : ∀ i, ((L0326Hi i).toQ : ℝ) - ((L0326Cq i).toQ : ℝ) ≤ ((L0326Wq i).toQ : ℝ) := by
  intro i
  have h : (L0326Hi i).toQ - (L0326Cq i).toQ ≤ (L0326Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0326Ctx : NLCtx L0326Cert :=
  mkCtx L0326Cert L0326Hlo L0326Hhi L0326Hwlo L0326Hwhi

/-- **The packed terminal accepts `L0326`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0326Term : pCheckTerm L0326W L0326Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0326TermPos : ∀ x ∈ L0326Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0326Ctx) L0326W_le L0326W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0326Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0326Shape pshapes_len)
    L0326Shape hpos hfoldPS L0326Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0326Bank {x : Fin 6 → ℝ} (hx : x ∈ L0326Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0326TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0327 -/

def L0327Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0327Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0327Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0327Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0327Cert : NLICert6 := mkRad2Cert L0327Lo L0327Hi L0327Cq L0327Wq

def L0327W : Fin 6 → PInt := rad2W L0327Cert

theorem L0327W_le : ∀ i, (L0327Cert.wq i).toQ ≤ (L0327W i).toQ := rad2W_le _

theorem L0327W_nonneg : ∀ i, 0 ≤ (L0327Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0327Wq i).toQ := by fin_cases i <;> norm_num [L0327Wq, QR.toQ]
  exact h

theorem L0327Shape : L0327Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0327Hlo : ∀ i, ((L0327Lo i).toQ : ℝ) ≤ ((L0327Cq i).toQ : ℝ) := by
  intro i
  have h : (L0327Lo i).toQ ≤ (L0327Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0327Hhi : ∀ i, ((L0327Cq i).toQ : ℝ) ≤ ((L0327Hi i).toQ : ℝ) := by
  intro i
  have h : (L0327Cq i).toQ ≤ (L0327Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0327Hwlo : ∀ i, ((L0327Cq i).toQ : ℝ) - ((L0327Lo i).toQ : ℝ) ≤ ((L0327Wq i).toQ : ℝ) := by
  intro i
  have h : (L0327Cq i).toQ - (L0327Lo i).toQ ≤ (L0327Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0327Hwhi : ∀ i, ((L0327Hi i).toQ : ℝ) - ((L0327Cq i).toQ : ℝ) ≤ ((L0327Wq i).toQ : ℝ) := by
  intro i
  have h : (L0327Hi i).toQ - (L0327Cq i).toQ ≤ (L0327Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0327Ctx : NLCtx L0327Cert :=
  mkCtx L0327Cert L0327Hlo L0327Hhi L0327Hwlo L0327Hwhi

/-- **The packed terminal accepts `L0327`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0327Term : pCheckTerm L0327W L0327Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0327TermPos : ∀ x ∈ L0327Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0327Ctx) L0327W_le L0327W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0327Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0327Shape pshapes_len)
    L0327Shape hpos hfoldPS L0327Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0327Bank {x : Fin 6 → ℝ} (hx : x ∈ L0327Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0327TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0328 -/

def L0328Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0328Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0328Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0328Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0328Cert : NLICert6 := mkRad2Cert L0328Lo L0328Hi L0328Cq L0328Wq

def L0328W : Fin 6 → PInt := rad2W L0328Cert

theorem L0328W_le : ∀ i, (L0328Cert.wq i).toQ ≤ (L0328W i).toQ := rad2W_le _

theorem L0328W_nonneg : ∀ i, 0 ≤ (L0328Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0328Wq i).toQ := by fin_cases i <;> norm_num [L0328Wq, QR.toQ]
  exact h

theorem L0328Shape : L0328Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0328Hlo : ∀ i, ((L0328Lo i).toQ : ℝ) ≤ ((L0328Cq i).toQ : ℝ) := by
  intro i
  have h : (L0328Lo i).toQ ≤ (L0328Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0328Hhi : ∀ i, ((L0328Cq i).toQ : ℝ) ≤ ((L0328Hi i).toQ : ℝ) := by
  intro i
  have h : (L0328Cq i).toQ ≤ (L0328Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0328Hwlo : ∀ i, ((L0328Cq i).toQ : ℝ) - ((L0328Lo i).toQ : ℝ) ≤ ((L0328Wq i).toQ : ℝ) := by
  intro i
  have h : (L0328Cq i).toQ - (L0328Lo i).toQ ≤ (L0328Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0328Hwhi : ∀ i, ((L0328Hi i).toQ : ℝ) - ((L0328Cq i).toQ : ℝ) ≤ ((L0328Wq i).toQ : ℝ) := by
  intro i
  have h : (L0328Hi i).toQ - (L0328Cq i).toQ ≤ (L0328Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0328Ctx : NLCtx L0328Cert :=
  mkCtx L0328Cert L0328Hlo L0328Hhi L0328Hwlo L0328Hwhi

/-- **The packed terminal accepts `L0328`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0328Term : pCheckTerm L0328W L0328Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0328TermPos : ∀ x ∈ L0328Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0328Ctx) L0328W_le L0328W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0328Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0328Shape pshapes_len)
    L0328Shape hpos hfoldPS L0328Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0328Bank {x : Fin 6 → ℝ} (hx : x ∈ L0328Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0328TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0329 -/

def L0329Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0329Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0329Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0329Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0329Cert : NLICert6 := mkRad2Cert L0329Lo L0329Hi L0329Cq L0329Wq

def L0329W : Fin 6 → PInt := rad2W L0329Cert

theorem L0329W_le : ∀ i, (L0329Cert.wq i).toQ ≤ (L0329W i).toQ := rad2W_le _

theorem L0329W_nonneg : ∀ i, 0 ≤ (L0329Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0329Wq i).toQ := by fin_cases i <;> norm_num [L0329Wq, QR.toQ]
  exact h

theorem L0329Shape : L0329Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0329Hlo : ∀ i, ((L0329Lo i).toQ : ℝ) ≤ ((L0329Cq i).toQ : ℝ) := by
  intro i
  have h : (L0329Lo i).toQ ≤ (L0329Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0329Hhi : ∀ i, ((L0329Cq i).toQ : ℝ) ≤ ((L0329Hi i).toQ : ℝ) := by
  intro i
  have h : (L0329Cq i).toQ ≤ (L0329Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0329Hwlo : ∀ i, ((L0329Cq i).toQ : ℝ) - ((L0329Lo i).toQ : ℝ) ≤ ((L0329Wq i).toQ : ℝ) := by
  intro i
  have h : (L0329Cq i).toQ - (L0329Lo i).toQ ≤ (L0329Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0329Hwhi : ∀ i, ((L0329Hi i).toQ : ℝ) - ((L0329Cq i).toQ : ℝ) ≤ ((L0329Wq i).toQ : ℝ) := by
  intro i
  have h : (L0329Hi i).toQ - (L0329Cq i).toQ ≤ (L0329Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0329Ctx : NLCtx L0329Cert :=
  mkCtx L0329Cert L0329Hlo L0329Hhi L0329Hwlo L0329Hwhi

/-- **The packed terminal accepts `L0329`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0329Term : pCheckTerm L0329W L0329Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0329TermPos : ∀ x ∈ L0329Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0329Ctx) L0329W_le L0329W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0329Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0329Shape pshapes_len)
    L0329Shape hpos hfoldPS L0329Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0329Bank {x : Fin 6 → ℝ} (hx : x ∈ L0329Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0329TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0330 -/

def L0330Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0330Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0330Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0330Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0330Cert : NLICert6 := mkRad2Cert L0330Lo L0330Hi L0330Cq L0330Wq

def L0330W : Fin 6 → PInt := rad2W L0330Cert

theorem L0330W_le : ∀ i, (L0330Cert.wq i).toQ ≤ (L0330W i).toQ := rad2W_le _

theorem L0330W_nonneg : ∀ i, 0 ≤ (L0330Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0330Wq i).toQ := by fin_cases i <;> norm_num [L0330Wq, QR.toQ]
  exact h

theorem L0330Shape : L0330Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0330Hlo : ∀ i, ((L0330Lo i).toQ : ℝ) ≤ ((L0330Cq i).toQ : ℝ) := by
  intro i
  have h : (L0330Lo i).toQ ≤ (L0330Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0330Hhi : ∀ i, ((L0330Cq i).toQ : ℝ) ≤ ((L0330Hi i).toQ : ℝ) := by
  intro i
  have h : (L0330Cq i).toQ ≤ (L0330Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0330Hwlo : ∀ i, ((L0330Cq i).toQ : ℝ) - ((L0330Lo i).toQ : ℝ) ≤ ((L0330Wq i).toQ : ℝ) := by
  intro i
  have h : (L0330Cq i).toQ - (L0330Lo i).toQ ≤ (L0330Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0330Hwhi : ∀ i, ((L0330Hi i).toQ : ℝ) - ((L0330Cq i).toQ : ℝ) ≤ ((L0330Wq i).toQ : ℝ) := by
  intro i
  have h : (L0330Hi i).toQ - (L0330Cq i).toQ ≤ (L0330Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0330Ctx : NLCtx L0330Cert :=
  mkCtx L0330Cert L0330Hlo L0330Hhi L0330Hwlo L0330Hwhi

/-- **The packed terminal accepts `L0330`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0330Term : pCheckTerm L0330W L0330Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0330TermPos : ∀ x ∈ L0330Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0330Ctx) L0330W_le L0330W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0330Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0330Shape pshapes_len)
    L0330Shape hpos hfoldPS L0330Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0330Bank {x : Fin 6 → ℝ} (hx : x ∈ L0330Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0330TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0331 -/

def L0331Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0331Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0331Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0331Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0331Cert : NLICert6 := mkRad2Cert L0331Lo L0331Hi L0331Cq L0331Wq

def L0331W : Fin 6 → PInt := rad2W L0331Cert

theorem L0331W_le : ∀ i, (L0331Cert.wq i).toQ ≤ (L0331W i).toQ := rad2W_le _

theorem L0331W_nonneg : ∀ i, 0 ≤ (L0331Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0331Wq i).toQ := by fin_cases i <;> norm_num [L0331Wq, QR.toQ]
  exact h

theorem L0331Shape : L0331Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0331Hlo : ∀ i, ((L0331Lo i).toQ : ℝ) ≤ ((L0331Cq i).toQ : ℝ) := by
  intro i
  have h : (L0331Lo i).toQ ≤ (L0331Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0331Hhi : ∀ i, ((L0331Cq i).toQ : ℝ) ≤ ((L0331Hi i).toQ : ℝ) := by
  intro i
  have h : (L0331Cq i).toQ ≤ (L0331Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0331Hwlo : ∀ i, ((L0331Cq i).toQ : ℝ) - ((L0331Lo i).toQ : ℝ) ≤ ((L0331Wq i).toQ : ℝ) := by
  intro i
  have h : (L0331Cq i).toQ - (L0331Lo i).toQ ≤ (L0331Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0331Hwhi : ∀ i, ((L0331Hi i).toQ : ℝ) - ((L0331Cq i).toQ : ℝ) ≤ ((L0331Wq i).toQ : ℝ) := by
  intro i
  have h : (L0331Hi i).toQ - (L0331Cq i).toQ ≤ (L0331Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0331Ctx : NLCtx L0331Cert :=
  mkCtx L0331Cert L0331Hlo L0331Hhi L0331Hwlo L0331Hwhi

/-- **The packed terminal accepts `L0331`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0331Term : pCheckTerm L0331W L0331Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0331TermPos : ∀ x ∈ L0331Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0331Ctx) L0331W_le L0331W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0331Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0331Shape pshapes_len)
    L0331Shape hpos hfoldPS L0331Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0331Bank {x : Fin 6 → ℝ} (hx : x ∈ L0331Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0331TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0332 -/

def L0332Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0332Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0332Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0332Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0332Cert : NLICert6 := mkRad2Cert L0332Lo L0332Hi L0332Cq L0332Wq

def L0332W : Fin 6 → PInt := rad2W L0332Cert

theorem L0332W_le : ∀ i, (L0332Cert.wq i).toQ ≤ (L0332W i).toQ := rad2W_le _

theorem L0332W_nonneg : ∀ i, 0 ≤ (L0332Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0332Wq i).toQ := by fin_cases i <;> norm_num [L0332Wq, QR.toQ]
  exact h

theorem L0332Shape : L0332Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0332Hlo : ∀ i, ((L0332Lo i).toQ : ℝ) ≤ ((L0332Cq i).toQ : ℝ) := by
  intro i
  have h : (L0332Lo i).toQ ≤ (L0332Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0332Hhi : ∀ i, ((L0332Cq i).toQ : ℝ) ≤ ((L0332Hi i).toQ : ℝ) := by
  intro i
  have h : (L0332Cq i).toQ ≤ (L0332Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0332Hwlo : ∀ i, ((L0332Cq i).toQ : ℝ) - ((L0332Lo i).toQ : ℝ) ≤ ((L0332Wq i).toQ : ℝ) := by
  intro i
  have h : (L0332Cq i).toQ - (L0332Lo i).toQ ≤ (L0332Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0332Hwhi : ∀ i, ((L0332Hi i).toQ : ℝ) - ((L0332Cq i).toQ : ℝ) ≤ ((L0332Wq i).toQ : ℝ) := by
  intro i
  have h : (L0332Hi i).toQ - (L0332Cq i).toQ ≤ (L0332Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0332Ctx : NLCtx L0332Cert :=
  mkCtx L0332Cert L0332Hlo L0332Hhi L0332Hwlo L0332Hwhi

/-- **The packed terminal accepts `L0332`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0332Term : pCheckTerm L0332W L0332Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0332TermPos : ∀ x ∈ L0332Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0332Ctx) L0332W_le L0332W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0332Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0332Shape pshapes_len)
    L0332Shape hpos hfoldPS L0332Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0332Bank {x : Fin 6 → ℝ} (hx : x ∈ L0332Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0332TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0333 -/

def L0333Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0333Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0333Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0333Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0333Cert : NLICert6 := mkRad2Cert L0333Lo L0333Hi L0333Cq L0333Wq

def L0333W : Fin 6 → PInt := rad2W L0333Cert

theorem L0333W_le : ∀ i, (L0333Cert.wq i).toQ ≤ (L0333W i).toQ := rad2W_le _

theorem L0333W_nonneg : ∀ i, 0 ≤ (L0333Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0333Wq i).toQ := by fin_cases i <;> norm_num [L0333Wq, QR.toQ]
  exact h

theorem L0333Shape : L0333Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0333Hlo : ∀ i, ((L0333Lo i).toQ : ℝ) ≤ ((L0333Cq i).toQ : ℝ) := by
  intro i
  have h : (L0333Lo i).toQ ≤ (L0333Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0333Hhi : ∀ i, ((L0333Cq i).toQ : ℝ) ≤ ((L0333Hi i).toQ : ℝ) := by
  intro i
  have h : (L0333Cq i).toQ ≤ (L0333Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0333Hwlo : ∀ i, ((L0333Cq i).toQ : ℝ) - ((L0333Lo i).toQ : ℝ) ≤ ((L0333Wq i).toQ : ℝ) := by
  intro i
  have h : (L0333Cq i).toQ - (L0333Lo i).toQ ≤ (L0333Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0333Hwhi : ∀ i, ((L0333Hi i).toQ : ℝ) - ((L0333Cq i).toQ : ℝ) ≤ ((L0333Wq i).toQ : ℝ) := by
  intro i
  have h : (L0333Hi i).toQ - (L0333Cq i).toQ ≤ (L0333Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0333Ctx : NLCtx L0333Cert :=
  mkCtx L0333Cert L0333Hlo L0333Hhi L0333Hwlo L0333Hwhi

/-- **The packed terminal accepts `L0333`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0333Term : pCheckTerm L0333W L0333Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0333TermPos : ∀ x ∈ L0333Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0333Ctx) L0333W_le L0333W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0333Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0333Shape pshapes_len)
    L0333Shape hpos hfoldPS L0333Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0333Bank {x : Fin 6 → ℝ} (hx : x ∈ L0333Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0333TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0334 -/

def L0334Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0334Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0334Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0334Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0334Cert : NLICert6 := mkRad2Cert L0334Lo L0334Hi L0334Cq L0334Wq

def L0334W : Fin 6 → PInt := rad2W L0334Cert

theorem L0334W_le : ∀ i, (L0334Cert.wq i).toQ ≤ (L0334W i).toQ := rad2W_le _

theorem L0334W_nonneg : ∀ i, 0 ≤ (L0334Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0334Wq i).toQ := by fin_cases i <;> norm_num [L0334Wq, QR.toQ]
  exact h

theorem L0334Shape : L0334Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0334Hlo : ∀ i, ((L0334Lo i).toQ : ℝ) ≤ ((L0334Cq i).toQ : ℝ) := by
  intro i
  have h : (L0334Lo i).toQ ≤ (L0334Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0334Hhi : ∀ i, ((L0334Cq i).toQ : ℝ) ≤ ((L0334Hi i).toQ : ℝ) := by
  intro i
  have h : (L0334Cq i).toQ ≤ (L0334Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0334Hwlo : ∀ i, ((L0334Cq i).toQ : ℝ) - ((L0334Lo i).toQ : ℝ) ≤ ((L0334Wq i).toQ : ℝ) := by
  intro i
  have h : (L0334Cq i).toQ - (L0334Lo i).toQ ≤ (L0334Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0334Hwhi : ∀ i, ((L0334Hi i).toQ : ℝ) - ((L0334Cq i).toQ : ℝ) ≤ ((L0334Wq i).toQ : ℝ) := by
  intro i
  have h : (L0334Hi i).toQ - (L0334Cq i).toQ ≤ (L0334Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0334Ctx : NLCtx L0334Cert :=
  mkCtx L0334Cert L0334Hlo L0334Hhi L0334Hwlo L0334Hwhi

/-- **The packed terminal accepts `L0334`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0334Term : pCheckTerm L0334W L0334Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0334TermPos : ∀ x ∈ L0334Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0334Ctx) L0334W_le L0334W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0334Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0334Shape pshapes_len)
    L0334Shape hpos hfoldPS L0334Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0334Bank {x : Fin 6 → ℝ} (hx : x ∈ L0334Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0334TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0335 -/

def L0335Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0335Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0335Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0335Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0335Cert : NLICert6 := mkRad2Cert L0335Lo L0335Hi L0335Cq L0335Wq

def L0335W : Fin 6 → PInt := rad2W L0335Cert

theorem L0335W_le : ∀ i, (L0335Cert.wq i).toQ ≤ (L0335W i).toQ := rad2W_le _

theorem L0335W_nonneg : ∀ i, 0 ≤ (L0335Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0335Wq i).toQ := by fin_cases i <;> norm_num [L0335Wq, QR.toQ]
  exact h

theorem L0335Shape : L0335Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0335Hlo : ∀ i, ((L0335Lo i).toQ : ℝ) ≤ ((L0335Cq i).toQ : ℝ) := by
  intro i
  have h : (L0335Lo i).toQ ≤ (L0335Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0335Hhi : ∀ i, ((L0335Cq i).toQ : ℝ) ≤ ((L0335Hi i).toQ : ℝ) := by
  intro i
  have h : (L0335Cq i).toQ ≤ (L0335Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0335Hwlo : ∀ i, ((L0335Cq i).toQ : ℝ) - ((L0335Lo i).toQ : ℝ) ≤ ((L0335Wq i).toQ : ℝ) := by
  intro i
  have h : (L0335Cq i).toQ - (L0335Lo i).toQ ≤ (L0335Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0335Hwhi : ∀ i, ((L0335Hi i).toQ : ℝ) - ((L0335Cq i).toQ : ℝ) ≤ ((L0335Wq i).toQ : ℝ) := by
  intro i
  have h : (L0335Hi i).toQ - (L0335Cq i).toQ ≤ (L0335Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0335Ctx : NLCtx L0335Cert :=
  mkCtx L0335Cert L0335Hlo L0335Hhi L0335Hwlo L0335Hwhi

/-- **The packed terminal accepts `L0335`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0335Term : pCheckTerm L0335W L0335Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0335TermPos : ∀ x ∈ L0335Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0335Ctx) L0335W_le L0335W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0335Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0335Shape pshapes_len)
    L0335Shape hpos hfoldPS L0335Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0335Bank {x : Fin 6 → ℝ} (hx : x ∈ L0335Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0335TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
