/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_024 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0384 -/

def L0384Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0384Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0384Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0384Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0384Cert : NLICert6 := mkRad2Cert L0384Lo L0384Hi L0384Cq L0384Wq

def L0384W : Fin 6 → PInt := rad2W L0384Cert

theorem L0384W_le : ∀ i, (L0384Cert.wq i).toQ ≤ (L0384W i).toQ := rad2W_le _

theorem L0384W_nonneg : ∀ i, 0 ≤ (L0384Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0384Wq i).toQ := by fin_cases i <;> norm_num [L0384Wq, QR.toQ]
  exact h

theorem L0384Shape : L0384Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0384Hlo : ∀ i, ((L0384Lo i).toQ : ℝ) ≤ ((L0384Cq i).toQ : ℝ) := by
  intro i
  have h : (L0384Lo i).toQ ≤ (L0384Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0384Hhi : ∀ i, ((L0384Cq i).toQ : ℝ) ≤ ((L0384Hi i).toQ : ℝ) := by
  intro i
  have h : (L0384Cq i).toQ ≤ (L0384Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0384Hwlo : ∀ i, ((L0384Cq i).toQ : ℝ) - ((L0384Lo i).toQ : ℝ) ≤ ((L0384Wq i).toQ : ℝ) := by
  intro i
  have h : (L0384Cq i).toQ - (L0384Lo i).toQ ≤ (L0384Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0384Hwhi : ∀ i, ((L0384Hi i).toQ : ℝ) - ((L0384Cq i).toQ : ℝ) ≤ ((L0384Wq i).toQ : ℝ) := by
  intro i
  have h : (L0384Hi i).toQ - (L0384Cq i).toQ ≤ (L0384Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0384Ctx : NLCtx L0384Cert :=
  mkCtx L0384Cert L0384Hlo L0384Hhi L0384Hwlo L0384Hwhi

/-- **The packed terminal accepts `L0384`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0384Term : pCheckTerm L0384W L0384Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0384TermPos : ∀ x ∈ L0384Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0384Ctx) L0384W_le L0384W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0384Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0384Shape pshapes_len)
    L0384Shape hpos hfoldPS L0384Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0384Bank {x : Fin 6 → ℝ} (hx : x ∈ L0384Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0384TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0385 -/

def L0385Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0385Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0385Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0385Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0385Cert : NLICert6 := mkRad2Cert L0385Lo L0385Hi L0385Cq L0385Wq

def L0385W : Fin 6 → PInt := rad2W L0385Cert

theorem L0385W_le : ∀ i, (L0385Cert.wq i).toQ ≤ (L0385W i).toQ := rad2W_le _

theorem L0385W_nonneg : ∀ i, 0 ≤ (L0385Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0385Wq i).toQ := by fin_cases i <;> norm_num [L0385Wq, QR.toQ]
  exact h

theorem L0385Shape : L0385Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0385Hlo : ∀ i, ((L0385Lo i).toQ : ℝ) ≤ ((L0385Cq i).toQ : ℝ) := by
  intro i
  have h : (L0385Lo i).toQ ≤ (L0385Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0385Hhi : ∀ i, ((L0385Cq i).toQ : ℝ) ≤ ((L0385Hi i).toQ : ℝ) := by
  intro i
  have h : (L0385Cq i).toQ ≤ (L0385Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0385Hwlo : ∀ i, ((L0385Cq i).toQ : ℝ) - ((L0385Lo i).toQ : ℝ) ≤ ((L0385Wq i).toQ : ℝ) := by
  intro i
  have h : (L0385Cq i).toQ - (L0385Lo i).toQ ≤ (L0385Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0385Hwhi : ∀ i, ((L0385Hi i).toQ : ℝ) - ((L0385Cq i).toQ : ℝ) ≤ ((L0385Wq i).toQ : ℝ) := by
  intro i
  have h : (L0385Hi i).toQ - (L0385Cq i).toQ ≤ (L0385Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0385Ctx : NLCtx L0385Cert :=
  mkCtx L0385Cert L0385Hlo L0385Hhi L0385Hwlo L0385Hwhi

/-- **The packed terminal accepts `L0385`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0385Term : pCheckTerm L0385W L0385Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0385TermPos : ∀ x ∈ L0385Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0385Ctx) L0385W_le L0385W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0385Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0385Shape pshapes_len)
    L0385Shape hpos hfoldPS L0385Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0385Bank {x : Fin 6 → ℝ} (hx : x ∈ L0385Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0385TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0386 -/

def L0386Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0386Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0386Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(420279 : Int), 199999⟩]
def L0386Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0386Cert : NLICert6 := mkRad2Cert L0386Lo L0386Hi L0386Cq L0386Wq

def L0386W : Fin 6 → PInt := rad2W L0386Cert

theorem L0386W_le : ∀ i, (L0386Cert.wq i).toQ ≤ (L0386W i).toQ := rad2W_le _

theorem L0386W_nonneg : ∀ i, 0 ≤ (L0386Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0386Wq i).toQ := by fin_cases i <;> norm_num [L0386Wq, QR.toQ]
  exact h

theorem L0386Shape : L0386Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0386Hlo : ∀ i, ((L0386Lo i).toQ : ℝ) ≤ ((L0386Cq i).toQ : ℝ) := by
  intro i
  have h : (L0386Lo i).toQ ≤ (L0386Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0386Hhi : ∀ i, ((L0386Cq i).toQ : ℝ) ≤ ((L0386Hi i).toQ : ℝ) := by
  intro i
  have h : (L0386Cq i).toQ ≤ (L0386Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0386Hwlo : ∀ i, ((L0386Cq i).toQ : ℝ) - ((L0386Lo i).toQ : ℝ) ≤ ((L0386Wq i).toQ : ℝ) := by
  intro i
  have h : (L0386Cq i).toQ - (L0386Lo i).toQ ≤ (L0386Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0386Hwhi : ∀ i, ((L0386Hi i).toQ : ℝ) - ((L0386Cq i).toQ : ℝ) ≤ ((L0386Wq i).toQ : ℝ) := by
  intro i
  have h : (L0386Hi i).toQ - (L0386Cq i).toQ ≤ (L0386Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0386Ctx : NLCtx L0386Cert :=
  mkCtx L0386Cert L0386Hlo L0386Hhi L0386Hwlo L0386Hwhi

/-- **The packed terminal accepts `L0386`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0386Term : pCheckTerm L0386W L0386Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0386TermPos : ∀ x ∈ L0386Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0386Ctx) L0386W_le L0386W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0386Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0386Shape pshapes_len)
    L0386Shape hpos hfoldPS L0386Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0386Bank {x : Fin 6 → ℝ} (hx : x ∈ L0386Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0386TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0387 -/

def L0387Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0387Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0387Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0387Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0387Cert : NLICert6 := mkRad2Cert L0387Lo L0387Hi L0387Cq L0387Wq

def L0387W : Fin 6 → PInt := rad2W L0387Cert

theorem L0387W_le : ∀ i, (L0387Cert.wq i).toQ ≤ (L0387W i).toQ := rad2W_le _

theorem L0387W_nonneg : ∀ i, 0 ≤ (L0387Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0387Wq i).toQ := by fin_cases i <;> norm_num [L0387Wq, QR.toQ]
  exact h

theorem L0387Shape : L0387Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0387Hlo : ∀ i, ((L0387Lo i).toQ : ℝ) ≤ ((L0387Cq i).toQ : ℝ) := by
  intro i
  have h : (L0387Lo i).toQ ≤ (L0387Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0387Hhi : ∀ i, ((L0387Cq i).toQ : ℝ) ≤ ((L0387Hi i).toQ : ℝ) := by
  intro i
  have h : (L0387Cq i).toQ ≤ (L0387Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0387Hwlo : ∀ i, ((L0387Cq i).toQ : ℝ) - ((L0387Lo i).toQ : ℝ) ≤ ((L0387Wq i).toQ : ℝ) := by
  intro i
  have h : (L0387Cq i).toQ - (L0387Lo i).toQ ≤ (L0387Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0387Hwhi : ∀ i, ((L0387Hi i).toQ : ℝ) - ((L0387Cq i).toQ : ℝ) ≤ ((L0387Wq i).toQ : ℝ) := by
  intro i
  have h : (L0387Hi i).toQ - (L0387Cq i).toQ ≤ (L0387Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0387Ctx : NLCtx L0387Cert :=
  mkCtx L0387Cert L0387Hlo L0387Hhi L0387Hwlo L0387Hwhi

/-- **The packed terminal accepts `L0387`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0387Term : pCheckTerm L0387W L0387Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0387TermPos : ∀ x ∈ L0387Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0387Ctx) L0387W_le L0387W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0387Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0387Shape pshapes_len)
    L0387Shape hpos hfoldPS L0387Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0387Bank {x : Fin 6 → ℝ} (hx : x ∈ L0387Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0387TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0388 -/

def L0388Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0388Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0388Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0388Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0388Cert : NLICert6 := mkRad2Cert L0388Lo L0388Hi L0388Cq L0388Wq

def L0388W : Fin 6 → PInt := rad2W L0388Cert

theorem L0388W_le : ∀ i, (L0388Cert.wq i).toQ ≤ (L0388W i).toQ := rad2W_le _

theorem L0388W_nonneg : ∀ i, 0 ≤ (L0388Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0388Wq i).toQ := by fin_cases i <;> norm_num [L0388Wq, QR.toQ]
  exact h

theorem L0388Shape : L0388Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0388Hlo : ∀ i, ((L0388Lo i).toQ : ℝ) ≤ ((L0388Cq i).toQ : ℝ) := by
  intro i
  have h : (L0388Lo i).toQ ≤ (L0388Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0388Hhi : ∀ i, ((L0388Cq i).toQ : ℝ) ≤ ((L0388Hi i).toQ : ℝ) := by
  intro i
  have h : (L0388Cq i).toQ ≤ (L0388Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0388Hwlo : ∀ i, ((L0388Cq i).toQ : ℝ) - ((L0388Lo i).toQ : ℝ) ≤ ((L0388Wq i).toQ : ℝ) := by
  intro i
  have h : (L0388Cq i).toQ - (L0388Lo i).toQ ≤ (L0388Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0388Hwhi : ∀ i, ((L0388Hi i).toQ : ℝ) - ((L0388Cq i).toQ : ℝ) ≤ ((L0388Wq i).toQ : ℝ) := by
  intro i
  have h : (L0388Hi i).toQ - (L0388Cq i).toQ ≤ (L0388Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0388Ctx : NLCtx L0388Cert :=
  mkCtx L0388Cert L0388Hlo L0388Hhi L0388Hwlo L0388Hwhi

/-- **The packed terminal accepts `L0388`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0388Term : pCheckTerm L0388W L0388Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0388TermPos : ∀ x ∈ L0388Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0388Ctx) L0388W_le L0388W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0388Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0388Shape pshapes_len)
    L0388Shape hpos hfoldPS L0388Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0388Bank {x : Fin 6 → ℝ} (hx : x ∈ L0388Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0388TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0389 -/

def L0389Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0389Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0389Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0389Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0389Cert : NLICert6 := mkRad2Cert L0389Lo L0389Hi L0389Cq L0389Wq

def L0389W : Fin 6 → PInt := rad2W L0389Cert

theorem L0389W_le : ∀ i, (L0389Cert.wq i).toQ ≤ (L0389W i).toQ := rad2W_le _

theorem L0389W_nonneg : ∀ i, 0 ≤ (L0389Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0389Wq i).toQ := by fin_cases i <;> norm_num [L0389Wq, QR.toQ]
  exact h

theorem L0389Shape : L0389Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0389Hlo : ∀ i, ((L0389Lo i).toQ : ℝ) ≤ ((L0389Cq i).toQ : ℝ) := by
  intro i
  have h : (L0389Lo i).toQ ≤ (L0389Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0389Hhi : ∀ i, ((L0389Cq i).toQ : ℝ) ≤ ((L0389Hi i).toQ : ℝ) := by
  intro i
  have h : (L0389Cq i).toQ ≤ (L0389Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0389Hwlo : ∀ i, ((L0389Cq i).toQ : ℝ) - ((L0389Lo i).toQ : ℝ) ≤ ((L0389Wq i).toQ : ℝ) := by
  intro i
  have h : (L0389Cq i).toQ - (L0389Lo i).toQ ≤ (L0389Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0389Hwhi : ∀ i, ((L0389Hi i).toQ : ℝ) - ((L0389Cq i).toQ : ℝ) ≤ ((L0389Wq i).toQ : ℝ) := by
  intro i
  have h : (L0389Hi i).toQ - (L0389Cq i).toQ ≤ (L0389Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0389Ctx : NLCtx L0389Cert :=
  mkCtx L0389Cert L0389Hlo L0389Hhi L0389Hwlo L0389Hwhi

/-- **The packed terminal accepts `L0389`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0389Term : pCheckTerm L0389W L0389Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0389TermPos : ∀ x ∈ L0389Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0389Ctx) L0389W_le L0389W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0389Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0389Shape pshapes_len)
    L0389Shape hpos hfoldPS L0389Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0389Bank {x : Fin 6 → ℝ} (hx : x ∈ L0389Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0389TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0390 -/

def L0390Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0390Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0390Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0390Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0390Cert : NLICert6 := mkRad2Cert L0390Lo L0390Hi L0390Cq L0390Wq

def L0390W : Fin 6 → PInt := rad2W L0390Cert

theorem L0390W_le : ∀ i, (L0390Cert.wq i).toQ ≤ (L0390W i).toQ := rad2W_le _

theorem L0390W_nonneg : ∀ i, 0 ≤ (L0390Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0390Wq i).toQ := by fin_cases i <;> norm_num [L0390Wq, QR.toQ]
  exact h

theorem L0390Shape : L0390Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0390Hlo : ∀ i, ((L0390Lo i).toQ : ℝ) ≤ ((L0390Cq i).toQ : ℝ) := by
  intro i
  have h : (L0390Lo i).toQ ≤ (L0390Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0390Hhi : ∀ i, ((L0390Cq i).toQ : ℝ) ≤ ((L0390Hi i).toQ : ℝ) := by
  intro i
  have h : (L0390Cq i).toQ ≤ (L0390Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0390Hwlo : ∀ i, ((L0390Cq i).toQ : ℝ) - ((L0390Lo i).toQ : ℝ) ≤ ((L0390Wq i).toQ : ℝ) := by
  intro i
  have h : (L0390Cq i).toQ - (L0390Lo i).toQ ≤ (L0390Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0390Hwhi : ∀ i, ((L0390Hi i).toQ : ℝ) - ((L0390Cq i).toQ : ℝ) ≤ ((L0390Wq i).toQ : ℝ) := by
  intro i
  have h : (L0390Hi i).toQ - (L0390Cq i).toQ ≤ (L0390Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0390Ctx : NLCtx L0390Cert :=
  mkCtx L0390Cert L0390Hlo L0390Hhi L0390Hwlo L0390Hwhi

/-- **The packed terminal accepts `L0390`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0390Term : pCheckTerm L0390W L0390Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0390TermPos : ∀ x ∈ L0390Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0390Ctx) L0390W_le L0390W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0390Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0390Shape pshapes_len)
    L0390Shape hpos hfoldPS L0390Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0390Bank {x : Fin 6 → ℝ} (hx : x ∈ L0390Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0390TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0391 -/

def L0391Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0391Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0391Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0391Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0391Cert : NLICert6 := mkRad2Cert L0391Lo L0391Hi L0391Cq L0391Wq

def L0391W : Fin 6 → PInt := rad2W L0391Cert

theorem L0391W_le : ∀ i, (L0391Cert.wq i).toQ ≤ (L0391W i).toQ := rad2W_le _

theorem L0391W_nonneg : ∀ i, 0 ≤ (L0391Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0391Wq i).toQ := by fin_cases i <;> norm_num [L0391Wq, QR.toQ]
  exact h

theorem L0391Shape : L0391Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0391Hlo : ∀ i, ((L0391Lo i).toQ : ℝ) ≤ ((L0391Cq i).toQ : ℝ) := by
  intro i
  have h : (L0391Lo i).toQ ≤ (L0391Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0391Hhi : ∀ i, ((L0391Cq i).toQ : ℝ) ≤ ((L0391Hi i).toQ : ℝ) := by
  intro i
  have h : (L0391Cq i).toQ ≤ (L0391Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0391Hwlo : ∀ i, ((L0391Cq i).toQ : ℝ) - ((L0391Lo i).toQ : ℝ) ≤ ((L0391Wq i).toQ : ℝ) := by
  intro i
  have h : (L0391Cq i).toQ - (L0391Lo i).toQ ≤ (L0391Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0391Hwhi : ∀ i, ((L0391Hi i).toQ : ℝ) - ((L0391Cq i).toQ : ℝ) ≤ ((L0391Wq i).toQ : ℝ) := by
  intro i
  have h : (L0391Hi i).toQ - (L0391Cq i).toQ ≤ (L0391Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0391Ctx : NLCtx L0391Cert :=
  mkCtx L0391Cert L0391Hlo L0391Hhi L0391Hwlo L0391Hwhi

/-- **The packed terminal accepts `L0391`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0391Term : pCheckTerm L0391W L0391Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0391TermPos : ∀ x ∈ L0391Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0391Ctx) L0391W_le L0391W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0391Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0391Shape pshapes_len)
    L0391Shape hpos hfoldPS L0391Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0391Bank {x : Fin 6 → ℝ} (hx : x ∈ L0391Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0391TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0392 -/

def L0392Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0392Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0392Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0392Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0392Cert : NLICert6 := mkRad2Cert L0392Lo L0392Hi L0392Cq L0392Wq

def L0392W : Fin 6 → PInt := rad2W L0392Cert

theorem L0392W_le : ∀ i, (L0392Cert.wq i).toQ ≤ (L0392W i).toQ := rad2W_le _

theorem L0392W_nonneg : ∀ i, 0 ≤ (L0392Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0392Wq i).toQ := by fin_cases i <;> norm_num [L0392Wq, QR.toQ]
  exact h

theorem L0392Shape : L0392Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0392Hlo : ∀ i, ((L0392Lo i).toQ : ℝ) ≤ ((L0392Cq i).toQ : ℝ) := by
  intro i
  have h : (L0392Lo i).toQ ≤ (L0392Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0392Hhi : ∀ i, ((L0392Cq i).toQ : ℝ) ≤ ((L0392Hi i).toQ : ℝ) := by
  intro i
  have h : (L0392Cq i).toQ ≤ (L0392Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0392Hwlo : ∀ i, ((L0392Cq i).toQ : ℝ) - ((L0392Lo i).toQ : ℝ) ≤ ((L0392Wq i).toQ : ℝ) := by
  intro i
  have h : (L0392Cq i).toQ - (L0392Lo i).toQ ≤ (L0392Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0392Hwhi : ∀ i, ((L0392Hi i).toQ : ℝ) - ((L0392Cq i).toQ : ℝ) ≤ ((L0392Wq i).toQ : ℝ) := by
  intro i
  have h : (L0392Hi i).toQ - (L0392Cq i).toQ ≤ (L0392Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0392Ctx : NLCtx L0392Cert :=
  mkCtx L0392Cert L0392Hlo L0392Hhi L0392Hwlo L0392Hwhi

/-- **The packed terminal accepts `L0392`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0392Term : pCheckTerm L0392W L0392Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0392TermPos : ∀ x ∈ L0392Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0392Ctx) L0392W_le L0392W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0392Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0392Shape pshapes_len)
    L0392Shape hpos hfoldPS L0392Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0392Bank {x : Fin 6 → ℝ} (hx : x ∈ L0392Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0392TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0393 -/

def L0393Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0393Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0393Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0393Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0393Cert : NLICert6 := mkRad2Cert L0393Lo L0393Hi L0393Cq L0393Wq

def L0393W : Fin 6 → PInt := rad2W L0393Cert

theorem L0393W_le : ∀ i, (L0393Cert.wq i).toQ ≤ (L0393W i).toQ := rad2W_le _

theorem L0393W_nonneg : ∀ i, 0 ≤ (L0393Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0393Wq i).toQ := by fin_cases i <;> norm_num [L0393Wq, QR.toQ]
  exact h

theorem L0393Shape : L0393Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0393Hlo : ∀ i, ((L0393Lo i).toQ : ℝ) ≤ ((L0393Cq i).toQ : ℝ) := by
  intro i
  have h : (L0393Lo i).toQ ≤ (L0393Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0393Hhi : ∀ i, ((L0393Cq i).toQ : ℝ) ≤ ((L0393Hi i).toQ : ℝ) := by
  intro i
  have h : (L0393Cq i).toQ ≤ (L0393Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0393Hwlo : ∀ i, ((L0393Cq i).toQ : ℝ) - ((L0393Lo i).toQ : ℝ) ≤ ((L0393Wq i).toQ : ℝ) := by
  intro i
  have h : (L0393Cq i).toQ - (L0393Lo i).toQ ≤ (L0393Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0393Hwhi : ∀ i, ((L0393Hi i).toQ : ℝ) - ((L0393Cq i).toQ : ℝ) ≤ ((L0393Wq i).toQ : ℝ) := by
  intro i
  have h : (L0393Hi i).toQ - (L0393Cq i).toQ ≤ (L0393Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0393Ctx : NLCtx L0393Cert :=
  mkCtx L0393Cert L0393Hlo L0393Hhi L0393Hwlo L0393Hwhi

/-- **The packed terminal accepts `L0393`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0393Term : pCheckTerm L0393W L0393Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0393TermPos : ∀ x ∈ L0393Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0393Ctx) L0393W_le L0393W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0393Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0393Shape pshapes_len)
    L0393Shape hpos hfoldPS L0393Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0393Bank {x : Fin 6 → ℝ} (hx : x ∈ L0393Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0393TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0394 -/

def L0394Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0394Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(52897 : Int), 24999⟩]
def L0394Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(420279 : Int), 199999⟩]
def L0394Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0394Cert : NLICert6 := mkRad2Cert L0394Lo L0394Hi L0394Cq L0394Wq

def L0394W : Fin 6 → PInt := rad2W L0394Cert

theorem L0394W_le : ∀ i, (L0394Cert.wq i).toQ ≤ (L0394W i).toQ := rad2W_le _

theorem L0394W_nonneg : ∀ i, 0 ≤ (L0394Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0394Wq i).toQ := by fin_cases i <;> norm_num [L0394Wq, QR.toQ]
  exact h

theorem L0394Shape : L0394Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0394Hlo : ∀ i, ((L0394Lo i).toQ : ℝ) ≤ ((L0394Cq i).toQ : ℝ) := by
  intro i
  have h : (L0394Lo i).toQ ≤ (L0394Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0394Hhi : ∀ i, ((L0394Cq i).toQ : ℝ) ≤ ((L0394Hi i).toQ : ℝ) := by
  intro i
  have h : (L0394Cq i).toQ ≤ (L0394Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0394Hwlo : ∀ i, ((L0394Cq i).toQ : ℝ) - ((L0394Lo i).toQ : ℝ) ≤ ((L0394Wq i).toQ : ℝ) := by
  intro i
  have h : (L0394Cq i).toQ - (L0394Lo i).toQ ≤ (L0394Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0394Hwhi : ∀ i, ((L0394Hi i).toQ : ℝ) - ((L0394Cq i).toQ : ℝ) ≤ ((L0394Wq i).toQ : ℝ) := by
  intro i
  have h : (L0394Hi i).toQ - (L0394Cq i).toQ ≤ (L0394Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0394Ctx : NLCtx L0394Cert :=
  mkCtx L0394Cert L0394Hlo L0394Hhi L0394Hwlo L0394Hwhi

/-- **The packed terminal accepts `L0394`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0394Term : pCheckTerm L0394W L0394Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0394TermPos : ∀ x ∈ L0394Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0394Ctx) L0394W_le L0394W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0394Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0394Shape pshapes_len)
    L0394Shape hpos hfoldPS L0394Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0394Bank {x : Fin 6 → ℝ} (hx : x ∈ L0394Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0394TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0395 -/

def L0395Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0395Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0395Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(420279 : Int), 199999⟩]
def L0395Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0395Cert : NLICert6 := mkRad2Cert L0395Lo L0395Hi L0395Cq L0395Wq

def L0395W : Fin 6 → PInt := rad2W L0395Cert

theorem L0395W_le : ∀ i, (L0395Cert.wq i).toQ ≤ (L0395W i).toQ := rad2W_le _

theorem L0395W_nonneg : ∀ i, 0 ≤ (L0395Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0395Wq i).toQ := by fin_cases i <;> norm_num [L0395Wq, QR.toQ]
  exact h

theorem L0395Shape : L0395Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0395Hlo : ∀ i, ((L0395Lo i).toQ : ℝ) ≤ ((L0395Cq i).toQ : ℝ) := by
  intro i
  have h : (L0395Lo i).toQ ≤ (L0395Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0395Hhi : ∀ i, ((L0395Cq i).toQ : ℝ) ≤ ((L0395Hi i).toQ : ℝ) := by
  intro i
  have h : (L0395Cq i).toQ ≤ (L0395Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0395Hwlo : ∀ i, ((L0395Cq i).toQ : ℝ) - ((L0395Lo i).toQ : ℝ) ≤ ((L0395Wq i).toQ : ℝ) := by
  intro i
  have h : (L0395Cq i).toQ - (L0395Lo i).toQ ≤ (L0395Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0395Hwhi : ∀ i, ((L0395Hi i).toQ : ℝ) - ((L0395Cq i).toQ : ℝ) ≤ ((L0395Wq i).toQ : ℝ) := by
  intro i
  have h : (L0395Hi i).toQ - (L0395Cq i).toQ ≤ (L0395Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0395Ctx : NLCtx L0395Cert :=
  mkCtx L0395Cert L0395Hlo L0395Hhi L0395Hwlo L0395Hwhi

/-- **The packed terminal accepts `L0395`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0395Term : pCheckTerm L0395W L0395Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0395TermPos : ∀ x ∈ L0395Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0395Ctx) L0395W_le L0395W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0395Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0395Shape pshapes_len)
    L0395Shape hpos hfoldPS L0395Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0395Bank {x : Fin 6 → ℝ} (hx : x ∈ L0395Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0395TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0396 -/

def L0396Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0396Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0396Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0396Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0396Cert : NLICert6 := mkRad2Cert L0396Lo L0396Hi L0396Cq L0396Wq

def L0396W : Fin 6 → PInt := rad2W L0396Cert

theorem L0396W_le : ∀ i, (L0396Cert.wq i).toQ ≤ (L0396W i).toQ := rad2W_le _

theorem L0396W_nonneg : ∀ i, 0 ≤ (L0396Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0396Wq i).toQ := by fin_cases i <;> norm_num [L0396Wq, QR.toQ]
  exact h

theorem L0396Shape : L0396Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0396Hlo : ∀ i, ((L0396Lo i).toQ : ℝ) ≤ ((L0396Cq i).toQ : ℝ) := by
  intro i
  have h : (L0396Lo i).toQ ≤ (L0396Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0396Hhi : ∀ i, ((L0396Cq i).toQ : ℝ) ≤ ((L0396Hi i).toQ : ℝ) := by
  intro i
  have h : (L0396Cq i).toQ ≤ (L0396Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0396Hwlo : ∀ i, ((L0396Cq i).toQ : ℝ) - ((L0396Lo i).toQ : ℝ) ≤ ((L0396Wq i).toQ : ℝ) := by
  intro i
  have h : (L0396Cq i).toQ - (L0396Lo i).toQ ≤ (L0396Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0396Hwhi : ∀ i, ((L0396Hi i).toQ : ℝ) - ((L0396Cq i).toQ : ℝ) ≤ ((L0396Wq i).toQ : ℝ) := by
  intro i
  have h : (L0396Hi i).toQ - (L0396Cq i).toQ ≤ (L0396Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0396Ctx : NLCtx L0396Cert :=
  mkCtx L0396Cert L0396Hlo L0396Hhi L0396Hwlo L0396Hwhi

/-- **The packed terminal accepts `L0396`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0396Term : pCheckTerm L0396W L0396Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0396TermPos : ∀ x ∈ L0396Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0396Ctx) L0396W_le L0396W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0396Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0396Shape pshapes_len)
    L0396Shape hpos hfoldPS L0396Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0396Bank {x : Fin 6 → ℝ} (hx : x ∈ L0396Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0396TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0397 -/

def L0397Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0397Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0397Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0397Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0397Cert : NLICert6 := mkRad2Cert L0397Lo L0397Hi L0397Cq L0397Wq

def L0397W : Fin 6 → PInt := rad2W L0397Cert

theorem L0397W_le : ∀ i, (L0397Cert.wq i).toQ ≤ (L0397W i).toQ := rad2W_le _

theorem L0397W_nonneg : ∀ i, 0 ≤ (L0397Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0397Wq i).toQ := by fin_cases i <;> norm_num [L0397Wq, QR.toQ]
  exact h

theorem L0397Shape : L0397Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0397Hlo : ∀ i, ((L0397Lo i).toQ : ℝ) ≤ ((L0397Cq i).toQ : ℝ) := by
  intro i
  have h : (L0397Lo i).toQ ≤ (L0397Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0397Hhi : ∀ i, ((L0397Cq i).toQ : ℝ) ≤ ((L0397Hi i).toQ : ℝ) := by
  intro i
  have h : (L0397Cq i).toQ ≤ (L0397Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0397Hwlo : ∀ i, ((L0397Cq i).toQ : ℝ) - ((L0397Lo i).toQ : ℝ) ≤ ((L0397Wq i).toQ : ℝ) := by
  intro i
  have h : (L0397Cq i).toQ - (L0397Lo i).toQ ≤ (L0397Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0397Hwhi : ∀ i, ((L0397Hi i).toQ : ℝ) - ((L0397Cq i).toQ : ℝ) ≤ ((L0397Wq i).toQ : ℝ) := by
  intro i
  have h : (L0397Hi i).toQ - (L0397Cq i).toQ ≤ (L0397Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0397Ctx : NLCtx L0397Cert :=
  mkCtx L0397Cert L0397Hlo L0397Hhi L0397Hwlo L0397Hwhi

/-- **The packed terminal accepts `L0397`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0397Term : pCheckTerm L0397W L0397Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0397TermPos : ∀ x ∈ L0397Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0397Ctx) L0397W_le L0397W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0397Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0397Shape pshapes_len)
    L0397Shape hpos hfoldPS L0397Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0397Bank {x : Fin 6 → ℝ} (hx : x ∈ L0397Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0397TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0398 -/

def L0398Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0398Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(52897 : Int), 24999⟩]
def L0398Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(420279 : Int), 199999⟩]
def L0398Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0398Cert : NLICert6 := mkRad2Cert L0398Lo L0398Hi L0398Cq L0398Wq

def L0398W : Fin 6 → PInt := rad2W L0398Cert

theorem L0398W_le : ∀ i, (L0398Cert.wq i).toQ ≤ (L0398W i).toQ := rad2W_le _

theorem L0398W_nonneg : ∀ i, 0 ≤ (L0398Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0398Wq i).toQ := by fin_cases i <;> norm_num [L0398Wq, QR.toQ]
  exact h

theorem L0398Shape : L0398Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0398Hlo : ∀ i, ((L0398Lo i).toQ : ℝ) ≤ ((L0398Cq i).toQ : ℝ) := by
  intro i
  have h : (L0398Lo i).toQ ≤ (L0398Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0398Hhi : ∀ i, ((L0398Cq i).toQ : ℝ) ≤ ((L0398Hi i).toQ : ℝ) := by
  intro i
  have h : (L0398Cq i).toQ ≤ (L0398Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0398Hwlo : ∀ i, ((L0398Cq i).toQ : ℝ) - ((L0398Lo i).toQ : ℝ) ≤ ((L0398Wq i).toQ : ℝ) := by
  intro i
  have h : (L0398Cq i).toQ - (L0398Lo i).toQ ≤ (L0398Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0398Hwhi : ∀ i, ((L0398Hi i).toQ : ℝ) - ((L0398Cq i).toQ : ℝ) ≤ ((L0398Wq i).toQ : ℝ) := by
  intro i
  have h : (L0398Hi i).toQ - (L0398Cq i).toQ ≤ (L0398Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0398Ctx : NLCtx L0398Cert :=
  mkCtx L0398Cert L0398Hlo L0398Hhi L0398Hwlo L0398Hwhi

/-- **The packed terminal accepts `L0398`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0398Term : pCheckTerm L0398W L0398Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0398TermPos : ∀ x ∈ L0398Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0398Ctx) L0398W_le L0398W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0398Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0398Shape pshapes_len)
    L0398Shape hpos hfoldPS L0398Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0398Bank {x : Fin 6 → ℝ} (hx : x ∈ L0398Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0398TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0399 -/

def L0399Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0399Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0399Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(420279 : Int), 199999⟩]
def L0399Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0399Cert : NLICert6 := mkRad2Cert L0399Lo L0399Hi L0399Cq L0399Wq

def L0399W : Fin 6 → PInt := rad2W L0399Cert

theorem L0399W_le : ∀ i, (L0399Cert.wq i).toQ ≤ (L0399W i).toQ := rad2W_le _

theorem L0399W_nonneg : ∀ i, 0 ≤ (L0399Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0399Wq i).toQ := by fin_cases i <;> norm_num [L0399Wq, QR.toQ]
  exact h

theorem L0399Shape : L0399Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0399Hlo : ∀ i, ((L0399Lo i).toQ : ℝ) ≤ ((L0399Cq i).toQ : ℝ) := by
  intro i
  have h : (L0399Lo i).toQ ≤ (L0399Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0399Hhi : ∀ i, ((L0399Cq i).toQ : ℝ) ≤ ((L0399Hi i).toQ : ℝ) := by
  intro i
  have h : (L0399Cq i).toQ ≤ (L0399Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0399Hwlo : ∀ i, ((L0399Cq i).toQ : ℝ) - ((L0399Lo i).toQ : ℝ) ≤ ((L0399Wq i).toQ : ℝ) := by
  intro i
  have h : (L0399Cq i).toQ - (L0399Lo i).toQ ≤ (L0399Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0399Hwhi : ∀ i, ((L0399Hi i).toQ : ℝ) - ((L0399Cq i).toQ : ℝ) ≤ ((L0399Wq i).toQ : ℝ) := by
  intro i
  have h : (L0399Hi i).toQ - (L0399Cq i).toQ ≤ (L0399Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0399Ctx : NLCtx L0399Cert :=
  mkCtx L0399Cert L0399Hlo L0399Hhi L0399Hwlo L0399Hwhi

/-- **The packed terminal accepts `L0399`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0399Term : pCheckTerm L0399W L0399Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0399TermPos : ∀ x ∈ L0399Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0399Ctx) L0399W_le L0399W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0399Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0399Shape pshapes_len)
    L0399Shape hpos hfoldPS L0399Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0399Bank {x : Fin 6 → ℝ} (hx : x ∈ L0399Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0399TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
