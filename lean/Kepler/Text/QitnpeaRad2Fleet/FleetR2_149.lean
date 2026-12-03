/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_149 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2384 -/

def L2384Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2384Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2384Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2384Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2384Cert : NLICert6 := mkRad2Cert L2384Lo L2384Hi L2384Cq L2384Wq

def L2384W : Fin 6 → PInt := rad2W L2384Cert

theorem L2384W_le : ∀ i, (L2384Cert.wq i).toQ ≤ (L2384W i).toQ := rad2W_le _

theorem L2384W_nonneg : ∀ i, 0 ≤ (L2384Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2384Wq i).toQ := by fin_cases i <;> norm_num [L2384Wq, QR.toQ]
  exact h

theorem L2384Shape : L2384Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2384Hlo : ∀ i, ((L2384Lo i).toQ : ℝ) ≤ ((L2384Cq i).toQ : ℝ) := by
  intro i
  have h : (L2384Lo i).toQ ≤ (L2384Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2384Hhi : ∀ i, ((L2384Cq i).toQ : ℝ) ≤ ((L2384Hi i).toQ : ℝ) := by
  intro i
  have h : (L2384Cq i).toQ ≤ (L2384Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2384Hwlo : ∀ i, ((L2384Cq i).toQ : ℝ) - ((L2384Lo i).toQ : ℝ) ≤ ((L2384Wq i).toQ : ℝ) := by
  intro i
  have h : (L2384Cq i).toQ - (L2384Lo i).toQ ≤ (L2384Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2384Hwhi : ∀ i, ((L2384Hi i).toQ : ℝ) - ((L2384Cq i).toQ : ℝ) ≤ ((L2384Wq i).toQ : ℝ) := by
  intro i
  have h : (L2384Hi i).toQ - (L2384Cq i).toQ ≤ (L2384Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2384Ctx : NLCtx L2384Cert :=
  mkCtx L2384Cert L2384Hlo L2384Hhi L2384Hwlo L2384Hwhi

/-- **The packed terminal accepts `L2384`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2384Term : pCheckTerm L2384W L2384Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2384TermPos : ∀ x ∈ L2384Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2384Ctx) L2384W_le L2384W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2384Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2384Shape pshapes_len)
    L2384Shape hpos hfoldPS L2384Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2384Bank {x : Fin 6 → ℝ} (hx : x ∈ L2384Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2384TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2385 -/

def L2385Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2385Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2385Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2385Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2385Cert : NLICert6 := mkRad2Cert L2385Lo L2385Hi L2385Cq L2385Wq

def L2385W : Fin 6 → PInt := rad2W L2385Cert

theorem L2385W_le : ∀ i, (L2385Cert.wq i).toQ ≤ (L2385W i).toQ := rad2W_le _

theorem L2385W_nonneg : ∀ i, 0 ≤ (L2385Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2385Wq i).toQ := by fin_cases i <;> norm_num [L2385Wq, QR.toQ]
  exact h

theorem L2385Shape : L2385Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2385Hlo : ∀ i, ((L2385Lo i).toQ : ℝ) ≤ ((L2385Cq i).toQ : ℝ) := by
  intro i
  have h : (L2385Lo i).toQ ≤ (L2385Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2385Hhi : ∀ i, ((L2385Cq i).toQ : ℝ) ≤ ((L2385Hi i).toQ : ℝ) := by
  intro i
  have h : (L2385Cq i).toQ ≤ (L2385Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2385Hwlo : ∀ i, ((L2385Cq i).toQ : ℝ) - ((L2385Lo i).toQ : ℝ) ≤ ((L2385Wq i).toQ : ℝ) := by
  intro i
  have h : (L2385Cq i).toQ - (L2385Lo i).toQ ≤ (L2385Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2385Hwhi : ∀ i, ((L2385Hi i).toQ : ℝ) - ((L2385Cq i).toQ : ℝ) ≤ ((L2385Wq i).toQ : ℝ) := by
  intro i
  have h : (L2385Hi i).toQ - (L2385Cq i).toQ ≤ (L2385Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2385Ctx : NLCtx L2385Cert :=
  mkCtx L2385Cert L2385Hlo L2385Hhi L2385Hwlo L2385Hwhi

/-- **The packed terminal accepts `L2385`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2385Term : pCheckTerm L2385W L2385Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2385TermPos : ∀ x ∈ L2385Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2385Ctx) L2385W_le L2385W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2385Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2385Shape pshapes_len)
    L2385Shape hpos hfoldPS L2385Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2385Bank {x : Fin 6 → ℝ} (hx : x ∈ L2385Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2385TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2386 -/

def L2386Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2386Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2386Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2386Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2386Cert : NLICert6 := mkRad2Cert L2386Lo L2386Hi L2386Cq L2386Wq

def L2386W : Fin 6 → PInt := rad2W L2386Cert

theorem L2386W_le : ∀ i, (L2386Cert.wq i).toQ ≤ (L2386W i).toQ := rad2W_le _

theorem L2386W_nonneg : ∀ i, 0 ≤ (L2386Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2386Wq i).toQ := by fin_cases i <;> norm_num [L2386Wq, QR.toQ]
  exact h

theorem L2386Shape : L2386Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2386Hlo : ∀ i, ((L2386Lo i).toQ : ℝ) ≤ ((L2386Cq i).toQ : ℝ) := by
  intro i
  have h : (L2386Lo i).toQ ≤ (L2386Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2386Hhi : ∀ i, ((L2386Cq i).toQ : ℝ) ≤ ((L2386Hi i).toQ : ℝ) := by
  intro i
  have h : (L2386Cq i).toQ ≤ (L2386Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2386Hwlo : ∀ i, ((L2386Cq i).toQ : ℝ) - ((L2386Lo i).toQ : ℝ) ≤ ((L2386Wq i).toQ : ℝ) := by
  intro i
  have h : (L2386Cq i).toQ - (L2386Lo i).toQ ≤ (L2386Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2386Hwhi : ∀ i, ((L2386Hi i).toQ : ℝ) - ((L2386Cq i).toQ : ℝ) ≤ ((L2386Wq i).toQ : ℝ) := by
  intro i
  have h : (L2386Hi i).toQ - (L2386Cq i).toQ ≤ (L2386Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2386Ctx : NLCtx L2386Cert :=
  mkCtx L2386Cert L2386Hlo L2386Hhi L2386Hwlo L2386Hwhi

/-- **The packed terminal accepts `L2386`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2386Term : pCheckTerm L2386W L2386Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2386TermPos : ∀ x ∈ L2386Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2386Ctx) L2386W_le L2386W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2386Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2386Shape pshapes_len)
    L2386Shape hpos hfoldPS L2386Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2386Bank {x : Fin 6 → ℝ} (hx : x ∈ L2386Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2386TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2387 -/

def L2387Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2387Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2387Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2387Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2387Cert : NLICert6 := mkRad2Cert L2387Lo L2387Hi L2387Cq L2387Wq

def L2387W : Fin 6 → PInt := rad2W L2387Cert

theorem L2387W_le : ∀ i, (L2387Cert.wq i).toQ ≤ (L2387W i).toQ := rad2W_le _

theorem L2387W_nonneg : ∀ i, 0 ≤ (L2387Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2387Wq i).toQ := by fin_cases i <;> norm_num [L2387Wq, QR.toQ]
  exact h

theorem L2387Shape : L2387Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2387Hlo : ∀ i, ((L2387Lo i).toQ : ℝ) ≤ ((L2387Cq i).toQ : ℝ) := by
  intro i
  have h : (L2387Lo i).toQ ≤ (L2387Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2387Hhi : ∀ i, ((L2387Cq i).toQ : ℝ) ≤ ((L2387Hi i).toQ : ℝ) := by
  intro i
  have h : (L2387Cq i).toQ ≤ (L2387Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2387Hwlo : ∀ i, ((L2387Cq i).toQ : ℝ) - ((L2387Lo i).toQ : ℝ) ≤ ((L2387Wq i).toQ : ℝ) := by
  intro i
  have h : (L2387Cq i).toQ - (L2387Lo i).toQ ≤ (L2387Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2387Hwhi : ∀ i, ((L2387Hi i).toQ : ℝ) - ((L2387Cq i).toQ : ℝ) ≤ ((L2387Wq i).toQ : ℝ) := by
  intro i
  have h : (L2387Hi i).toQ - (L2387Cq i).toQ ≤ (L2387Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2387Ctx : NLCtx L2387Cert :=
  mkCtx L2387Cert L2387Hlo L2387Hhi L2387Hwlo L2387Hwhi

/-- **The packed terminal accepts `L2387`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2387Term : pCheckTerm L2387W L2387Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2387TermPos : ∀ x ∈ L2387Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2387Ctx) L2387W_le L2387W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2387Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2387Shape pshapes_len)
    L2387Shape hpos hfoldPS L2387Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2387Bank {x : Fin 6 → ℝ} (hx : x ∈ L2387Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2387TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2388 -/

def L2388Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2388Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2388Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2388Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2388Cert : NLICert6 := mkRad2Cert L2388Lo L2388Hi L2388Cq L2388Wq

def L2388W : Fin 6 → PInt := rad2W L2388Cert

theorem L2388W_le : ∀ i, (L2388Cert.wq i).toQ ≤ (L2388W i).toQ := rad2W_le _

theorem L2388W_nonneg : ∀ i, 0 ≤ (L2388Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2388Wq i).toQ := by fin_cases i <;> norm_num [L2388Wq, QR.toQ]
  exact h

theorem L2388Shape : L2388Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2388Hlo : ∀ i, ((L2388Lo i).toQ : ℝ) ≤ ((L2388Cq i).toQ : ℝ) := by
  intro i
  have h : (L2388Lo i).toQ ≤ (L2388Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2388Hhi : ∀ i, ((L2388Cq i).toQ : ℝ) ≤ ((L2388Hi i).toQ : ℝ) := by
  intro i
  have h : (L2388Cq i).toQ ≤ (L2388Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2388Hwlo : ∀ i, ((L2388Cq i).toQ : ℝ) - ((L2388Lo i).toQ : ℝ) ≤ ((L2388Wq i).toQ : ℝ) := by
  intro i
  have h : (L2388Cq i).toQ - (L2388Lo i).toQ ≤ (L2388Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2388Hwhi : ∀ i, ((L2388Hi i).toQ : ℝ) - ((L2388Cq i).toQ : ℝ) ≤ ((L2388Wq i).toQ : ℝ) := by
  intro i
  have h : (L2388Hi i).toQ - (L2388Cq i).toQ ≤ (L2388Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2388Ctx : NLCtx L2388Cert :=
  mkCtx L2388Cert L2388Hlo L2388Hhi L2388Hwlo L2388Hwhi

/-- **The packed terminal accepts `L2388`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2388Term : pCheckTerm L2388W L2388Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2388TermPos : ∀ x ∈ L2388Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2388Ctx) L2388W_le L2388W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2388Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2388Shape pshapes_len)
    L2388Shape hpos hfoldPS L2388Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2388Bank {x : Fin 6 → ℝ} (hx : x ∈ L2388Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2388TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2389 -/

def L2389Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2389Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2389Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2389Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2389Cert : NLICert6 := mkRad2Cert L2389Lo L2389Hi L2389Cq L2389Wq

def L2389W : Fin 6 → PInt := rad2W L2389Cert

theorem L2389W_le : ∀ i, (L2389Cert.wq i).toQ ≤ (L2389W i).toQ := rad2W_le _

theorem L2389W_nonneg : ∀ i, 0 ≤ (L2389Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2389Wq i).toQ := by fin_cases i <;> norm_num [L2389Wq, QR.toQ]
  exact h

theorem L2389Shape : L2389Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2389Hlo : ∀ i, ((L2389Lo i).toQ : ℝ) ≤ ((L2389Cq i).toQ : ℝ) := by
  intro i
  have h : (L2389Lo i).toQ ≤ (L2389Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2389Hhi : ∀ i, ((L2389Cq i).toQ : ℝ) ≤ ((L2389Hi i).toQ : ℝ) := by
  intro i
  have h : (L2389Cq i).toQ ≤ (L2389Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2389Hwlo : ∀ i, ((L2389Cq i).toQ : ℝ) - ((L2389Lo i).toQ : ℝ) ≤ ((L2389Wq i).toQ : ℝ) := by
  intro i
  have h : (L2389Cq i).toQ - (L2389Lo i).toQ ≤ (L2389Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2389Hwhi : ∀ i, ((L2389Hi i).toQ : ℝ) - ((L2389Cq i).toQ : ℝ) ≤ ((L2389Wq i).toQ : ℝ) := by
  intro i
  have h : (L2389Hi i).toQ - (L2389Cq i).toQ ≤ (L2389Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2389Ctx : NLCtx L2389Cert :=
  mkCtx L2389Cert L2389Hlo L2389Hhi L2389Hwlo L2389Hwhi

/-- **The packed terminal accepts `L2389`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2389Term : pCheckTerm L2389W L2389Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2389TermPos : ∀ x ∈ L2389Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2389Ctx) L2389W_le L2389W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2389Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2389Shape pshapes_len)
    L2389Shape hpos hfoldPS L2389Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2389Bank {x : Fin 6 → ℝ} (hx : x ∈ L2389Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2389TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2390 -/

def L2390Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2390Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2390Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2390Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2390Cert : NLICert6 := mkRad2Cert L2390Lo L2390Hi L2390Cq L2390Wq

def L2390W : Fin 6 → PInt := rad2W L2390Cert

theorem L2390W_le : ∀ i, (L2390Cert.wq i).toQ ≤ (L2390W i).toQ := rad2W_le _

theorem L2390W_nonneg : ∀ i, 0 ≤ (L2390Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2390Wq i).toQ := by fin_cases i <;> norm_num [L2390Wq, QR.toQ]
  exact h

theorem L2390Shape : L2390Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2390Hlo : ∀ i, ((L2390Lo i).toQ : ℝ) ≤ ((L2390Cq i).toQ : ℝ) := by
  intro i
  have h : (L2390Lo i).toQ ≤ (L2390Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2390Hhi : ∀ i, ((L2390Cq i).toQ : ℝ) ≤ ((L2390Hi i).toQ : ℝ) := by
  intro i
  have h : (L2390Cq i).toQ ≤ (L2390Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2390Hwlo : ∀ i, ((L2390Cq i).toQ : ℝ) - ((L2390Lo i).toQ : ℝ) ≤ ((L2390Wq i).toQ : ℝ) := by
  intro i
  have h : (L2390Cq i).toQ - (L2390Lo i).toQ ≤ (L2390Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2390Hwhi : ∀ i, ((L2390Hi i).toQ : ℝ) - ((L2390Cq i).toQ : ℝ) ≤ ((L2390Wq i).toQ : ℝ) := by
  intro i
  have h : (L2390Hi i).toQ - (L2390Cq i).toQ ≤ (L2390Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2390Ctx : NLCtx L2390Cert :=
  mkCtx L2390Cert L2390Hlo L2390Hhi L2390Hwlo L2390Hwhi

/-- **The packed terminal accepts `L2390`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2390Term : pCheckTerm L2390W L2390Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2390TermPos : ∀ x ∈ L2390Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2390Ctx) L2390W_le L2390W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2390Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2390Shape pshapes_len)
    L2390Shape hpos hfoldPS L2390Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2390Bank {x : Fin 6 → ℝ} (hx : x ∈ L2390Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2390TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2391 -/

def L2391Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2391Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2391Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2391Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2391Cert : NLICert6 := mkRad2Cert L2391Lo L2391Hi L2391Cq L2391Wq

def L2391W : Fin 6 → PInt := rad2W L2391Cert

theorem L2391W_le : ∀ i, (L2391Cert.wq i).toQ ≤ (L2391W i).toQ := rad2W_le _

theorem L2391W_nonneg : ∀ i, 0 ≤ (L2391Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2391Wq i).toQ := by fin_cases i <;> norm_num [L2391Wq, QR.toQ]
  exact h

theorem L2391Shape : L2391Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2391Hlo : ∀ i, ((L2391Lo i).toQ : ℝ) ≤ ((L2391Cq i).toQ : ℝ) := by
  intro i
  have h : (L2391Lo i).toQ ≤ (L2391Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2391Hhi : ∀ i, ((L2391Cq i).toQ : ℝ) ≤ ((L2391Hi i).toQ : ℝ) := by
  intro i
  have h : (L2391Cq i).toQ ≤ (L2391Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2391Hwlo : ∀ i, ((L2391Cq i).toQ : ℝ) - ((L2391Lo i).toQ : ℝ) ≤ ((L2391Wq i).toQ : ℝ) := by
  intro i
  have h : (L2391Cq i).toQ - (L2391Lo i).toQ ≤ (L2391Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2391Hwhi : ∀ i, ((L2391Hi i).toQ : ℝ) - ((L2391Cq i).toQ : ℝ) ≤ ((L2391Wq i).toQ : ℝ) := by
  intro i
  have h : (L2391Hi i).toQ - (L2391Cq i).toQ ≤ (L2391Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2391Ctx : NLCtx L2391Cert :=
  mkCtx L2391Cert L2391Hlo L2391Hhi L2391Hwlo L2391Hwhi

/-- **The packed terminal accepts `L2391`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2391Term : pCheckTerm L2391W L2391Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2391TermPos : ∀ x ∈ L2391Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2391Ctx) L2391W_le L2391W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2391Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2391Shape pshapes_len)
    L2391Shape hpos hfoldPS L2391Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2391Bank {x : Fin 6 → ℝ} (hx : x ∈ L2391Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2391TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2392 -/

def L2392Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2392Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2392Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2392Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2392Cert : NLICert6 := mkRad2Cert L2392Lo L2392Hi L2392Cq L2392Wq

def L2392W : Fin 6 → PInt := rad2W L2392Cert

theorem L2392W_le : ∀ i, (L2392Cert.wq i).toQ ≤ (L2392W i).toQ := rad2W_le _

theorem L2392W_nonneg : ∀ i, 0 ≤ (L2392Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2392Wq i).toQ := by fin_cases i <;> norm_num [L2392Wq, QR.toQ]
  exact h

theorem L2392Shape : L2392Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2392Hlo : ∀ i, ((L2392Lo i).toQ : ℝ) ≤ ((L2392Cq i).toQ : ℝ) := by
  intro i
  have h : (L2392Lo i).toQ ≤ (L2392Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2392Hhi : ∀ i, ((L2392Cq i).toQ : ℝ) ≤ ((L2392Hi i).toQ : ℝ) := by
  intro i
  have h : (L2392Cq i).toQ ≤ (L2392Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2392Hwlo : ∀ i, ((L2392Cq i).toQ : ℝ) - ((L2392Lo i).toQ : ℝ) ≤ ((L2392Wq i).toQ : ℝ) := by
  intro i
  have h : (L2392Cq i).toQ - (L2392Lo i).toQ ≤ (L2392Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2392Hwhi : ∀ i, ((L2392Hi i).toQ : ℝ) - ((L2392Cq i).toQ : ℝ) ≤ ((L2392Wq i).toQ : ℝ) := by
  intro i
  have h : (L2392Hi i).toQ - (L2392Cq i).toQ ≤ (L2392Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2392Ctx : NLCtx L2392Cert :=
  mkCtx L2392Cert L2392Hlo L2392Hhi L2392Hwlo L2392Hwhi

/-- **The packed terminal accepts `L2392`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2392Term : pCheckTerm L2392W L2392Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2392TermPos : ∀ x ∈ L2392Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2392Ctx) L2392W_le L2392W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2392Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2392Shape pshapes_len)
    L2392Shape hpos hfoldPS L2392Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2392Bank {x : Fin 6 → ℝ} (hx : x ∈ L2392Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2392TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2393 -/

def L2393Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2393Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2393Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2393Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2393Cert : NLICert6 := mkRad2Cert L2393Lo L2393Hi L2393Cq L2393Wq

def L2393W : Fin 6 → PInt := rad2W L2393Cert

theorem L2393W_le : ∀ i, (L2393Cert.wq i).toQ ≤ (L2393W i).toQ := rad2W_le _

theorem L2393W_nonneg : ∀ i, 0 ≤ (L2393Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2393Wq i).toQ := by fin_cases i <;> norm_num [L2393Wq, QR.toQ]
  exact h

theorem L2393Shape : L2393Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2393Hlo : ∀ i, ((L2393Lo i).toQ : ℝ) ≤ ((L2393Cq i).toQ : ℝ) := by
  intro i
  have h : (L2393Lo i).toQ ≤ (L2393Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2393Hhi : ∀ i, ((L2393Cq i).toQ : ℝ) ≤ ((L2393Hi i).toQ : ℝ) := by
  intro i
  have h : (L2393Cq i).toQ ≤ (L2393Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2393Hwlo : ∀ i, ((L2393Cq i).toQ : ℝ) - ((L2393Lo i).toQ : ℝ) ≤ ((L2393Wq i).toQ : ℝ) := by
  intro i
  have h : (L2393Cq i).toQ - (L2393Lo i).toQ ≤ (L2393Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2393Hwhi : ∀ i, ((L2393Hi i).toQ : ℝ) - ((L2393Cq i).toQ : ℝ) ≤ ((L2393Wq i).toQ : ℝ) := by
  intro i
  have h : (L2393Hi i).toQ - (L2393Cq i).toQ ≤ (L2393Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2393Ctx : NLCtx L2393Cert :=
  mkCtx L2393Cert L2393Hlo L2393Hhi L2393Hwlo L2393Hwhi

/-- **The packed terminal accepts `L2393`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2393Term : pCheckTerm L2393W L2393Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2393TermPos : ∀ x ∈ L2393Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2393Ctx) L2393W_le L2393W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2393Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2393Shape pshapes_len)
    L2393Shape hpos hfoldPS L2393Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2393Bank {x : Fin 6 → ℝ} (hx : x ∈ L2393Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2393TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2394 -/

def L2394Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2394Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2394Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2394Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2394Cert : NLICert6 := mkRad2Cert L2394Lo L2394Hi L2394Cq L2394Wq

def L2394W : Fin 6 → PInt := rad2W L2394Cert

theorem L2394W_le : ∀ i, (L2394Cert.wq i).toQ ≤ (L2394W i).toQ := rad2W_le _

theorem L2394W_nonneg : ∀ i, 0 ≤ (L2394Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2394Wq i).toQ := by fin_cases i <;> norm_num [L2394Wq, QR.toQ]
  exact h

theorem L2394Shape : L2394Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2394Hlo : ∀ i, ((L2394Lo i).toQ : ℝ) ≤ ((L2394Cq i).toQ : ℝ) := by
  intro i
  have h : (L2394Lo i).toQ ≤ (L2394Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2394Hhi : ∀ i, ((L2394Cq i).toQ : ℝ) ≤ ((L2394Hi i).toQ : ℝ) := by
  intro i
  have h : (L2394Cq i).toQ ≤ (L2394Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2394Hwlo : ∀ i, ((L2394Cq i).toQ : ℝ) - ((L2394Lo i).toQ : ℝ) ≤ ((L2394Wq i).toQ : ℝ) := by
  intro i
  have h : (L2394Cq i).toQ - (L2394Lo i).toQ ≤ (L2394Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2394Hwhi : ∀ i, ((L2394Hi i).toQ : ℝ) - ((L2394Cq i).toQ : ℝ) ≤ ((L2394Wq i).toQ : ℝ) := by
  intro i
  have h : (L2394Hi i).toQ - (L2394Cq i).toQ ≤ (L2394Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2394Ctx : NLCtx L2394Cert :=
  mkCtx L2394Cert L2394Hlo L2394Hhi L2394Hwlo L2394Hwhi

/-- **The packed terminal accepts `L2394`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2394Term : pCheckTerm L2394W L2394Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2394TermPos : ∀ x ∈ L2394Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2394Ctx) L2394W_le L2394W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2394Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2394Shape pshapes_len)
    L2394Shape hpos hfoldPS L2394Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2394Bank {x : Fin 6 → ℝ} (hx : x ∈ L2394Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2394TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2395 -/

def L2395Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2395Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2395Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2395Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2395Cert : NLICert6 := mkRad2Cert L2395Lo L2395Hi L2395Cq L2395Wq

def L2395W : Fin 6 → PInt := rad2W L2395Cert

theorem L2395W_le : ∀ i, (L2395Cert.wq i).toQ ≤ (L2395W i).toQ := rad2W_le _

theorem L2395W_nonneg : ∀ i, 0 ≤ (L2395Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2395Wq i).toQ := by fin_cases i <;> norm_num [L2395Wq, QR.toQ]
  exact h

theorem L2395Shape : L2395Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2395Hlo : ∀ i, ((L2395Lo i).toQ : ℝ) ≤ ((L2395Cq i).toQ : ℝ) := by
  intro i
  have h : (L2395Lo i).toQ ≤ (L2395Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2395Hhi : ∀ i, ((L2395Cq i).toQ : ℝ) ≤ ((L2395Hi i).toQ : ℝ) := by
  intro i
  have h : (L2395Cq i).toQ ≤ (L2395Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2395Hwlo : ∀ i, ((L2395Cq i).toQ : ℝ) - ((L2395Lo i).toQ : ℝ) ≤ ((L2395Wq i).toQ : ℝ) := by
  intro i
  have h : (L2395Cq i).toQ - (L2395Lo i).toQ ≤ (L2395Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2395Hwhi : ∀ i, ((L2395Hi i).toQ : ℝ) - ((L2395Cq i).toQ : ℝ) ≤ ((L2395Wq i).toQ : ℝ) := by
  intro i
  have h : (L2395Hi i).toQ - (L2395Cq i).toQ ≤ (L2395Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2395Ctx : NLCtx L2395Cert :=
  mkCtx L2395Cert L2395Hlo L2395Hhi L2395Hwlo L2395Hwhi

/-- **The packed terminal accepts `L2395`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2395Term : pCheckTerm L2395W L2395Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2395TermPos : ∀ x ∈ L2395Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2395Ctx) L2395W_le L2395W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2395Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2395Shape pshapes_len)
    L2395Shape hpos hfoldPS L2395Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2395Bank {x : Fin 6 → ℝ} (hx : x ∈ L2395Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2395TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2396 -/

def L2396Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2396Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2396Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2396Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2396Cert : NLICert6 := mkRad2Cert L2396Lo L2396Hi L2396Cq L2396Wq

def L2396W : Fin 6 → PInt := rad2W L2396Cert

theorem L2396W_le : ∀ i, (L2396Cert.wq i).toQ ≤ (L2396W i).toQ := rad2W_le _

theorem L2396W_nonneg : ∀ i, 0 ≤ (L2396Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2396Wq i).toQ := by fin_cases i <;> norm_num [L2396Wq, QR.toQ]
  exact h

theorem L2396Shape : L2396Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2396Hlo : ∀ i, ((L2396Lo i).toQ : ℝ) ≤ ((L2396Cq i).toQ : ℝ) := by
  intro i
  have h : (L2396Lo i).toQ ≤ (L2396Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2396Hhi : ∀ i, ((L2396Cq i).toQ : ℝ) ≤ ((L2396Hi i).toQ : ℝ) := by
  intro i
  have h : (L2396Cq i).toQ ≤ (L2396Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2396Hwlo : ∀ i, ((L2396Cq i).toQ : ℝ) - ((L2396Lo i).toQ : ℝ) ≤ ((L2396Wq i).toQ : ℝ) := by
  intro i
  have h : (L2396Cq i).toQ - (L2396Lo i).toQ ≤ (L2396Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2396Hwhi : ∀ i, ((L2396Hi i).toQ : ℝ) - ((L2396Cq i).toQ : ℝ) ≤ ((L2396Wq i).toQ : ℝ) := by
  intro i
  have h : (L2396Hi i).toQ - (L2396Cq i).toQ ≤ (L2396Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2396Ctx : NLCtx L2396Cert :=
  mkCtx L2396Cert L2396Hlo L2396Hhi L2396Hwlo L2396Hwhi

/-- **The packed terminal accepts `L2396`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2396Term : pCheckTerm L2396W L2396Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2396TermPos : ∀ x ∈ L2396Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2396Ctx) L2396W_le L2396W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2396Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2396Shape pshapes_len)
    L2396Shape hpos hfoldPS L2396Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2396Bank {x : Fin 6 → ℝ} (hx : x ∈ L2396Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2396TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2397 -/

def L2397Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2397Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2397Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2397Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2397Cert : NLICert6 := mkRad2Cert L2397Lo L2397Hi L2397Cq L2397Wq

def L2397W : Fin 6 → PInt := rad2W L2397Cert

theorem L2397W_le : ∀ i, (L2397Cert.wq i).toQ ≤ (L2397W i).toQ := rad2W_le _

theorem L2397W_nonneg : ∀ i, 0 ≤ (L2397Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2397Wq i).toQ := by fin_cases i <;> norm_num [L2397Wq, QR.toQ]
  exact h

theorem L2397Shape : L2397Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2397Hlo : ∀ i, ((L2397Lo i).toQ : ℝ) ≤ ((L2397Cq i).toQ : ℝ) := by
  intro i
  have h : (L2397Lo i).toQ ≤ (L2397Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2397Hhi : ∀ i, ((L2397Cq i).toQ : ℝ) ≤ ((L2397Hi i).toQ : ℝ) := by
  intro i
  have h : (L2397Cq i).toQ ≤ (L2397Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2397Hwlo : ∀ i, ((L2397Cq i).toQ : ℝ) - ((L2397Lo i).toQ : ℝ) ≤ ((L2397Wq i).toQ : ℝ) := by
  intro i
  have h : (L2397Cq i).toQ - (L2397Lo i).toQ ≤ (L2397Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2397Hwhi : ∀ i, ((L2397Hi i).toQ : ℝ) - ((L2397Cq i).toQ : ℝ) ≤ ((L2397Wq i).toQ : ℝ) := by
  intro i
  have h : (L2397Hi i).toQ - (L2397Cq i).toQ ≤ (L2397Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2397Ctx : NLCtx L2397Cert :=
  mkCtx L2397Cert L2397Hlo L2397Hhi L2397Hwlo L2397Hwhi

/-- **The packed terminal accepts `L2397`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2397Term : pCheckTerm L2397W L2397Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2397TermPos : ∀ x ∈ L2397Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2397Ctx) L2397W_le L2397W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2397Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2397Shape pshapes_len)
    L2397Shape hpos hfoldPS L2397Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2397Bank {x : Fin 6 → ℝ} (hx : x ∈ L2397Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2397TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2398 -/

def L2398Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2398Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2398Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2398Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2398Cert : NLICert6 := mkRad2Cert L2398Lo L2398Hi L2398Cq L2398Wq

def L2398W : Fin 6 → PInt := rad2W L2398Cert

theorem L2398W_le : ∀ i, (L2398Cert.wq i).toQ ≤ (L2398W i).toQ := rad2W_le _

theorem L2398W_nonneg : ∀ i, 0 ≤ (L2398Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2398Wq i).toQ := by fin_cases i <;> norm_num [L2398Wq, QR.toQ]
  exact h

theorem L2398Shape : L2398Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2398Hlo : ∀ i, ((L2398Lo i).toQ : ℝ) ≤ ((L2398Cq i).toQ : ℝ) := by
  intro i
  have h : (L2398Lo i).toQ ≤ (L2398Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2398Hhi : ∀ i, ((L2398Cq i).toQ : ℝ) ≤ ((L2398Hi i).toQ : ℝ) := by
  intro i
  have h : (L2398Cq i).toQ ≤ (L2398Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2398Hwlo : ∀ i, ((L2398Cq i).toQ : ℝ) - ((L2398Lo i).toQ : ℝ) ≤ ((L2398Wq i).toQ : ℝ) := by
  intro i
  have h : (L2398Cq i).toQ - (L2398Lo i).toQ ≤ (L2398Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2398Hwhi : ∀ i, ((L2398Hi i).toQ : ℝ) - ((L2398Cq i).toQ : ℝ) ≤ ((L2398Wq i).toQ : ℝ) := by
  intro i
  have h : (L2398Hi i).toQ - (L2398Cq i).toQ ≤ (L2398Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2398Ctx : NLCtx L2398Cert :=
  mkCtx L2398Cert L2398Hlo L2398Hhi L2398Hwlo L2398Hwhi

/-- **The packed terminal accepts `L2398`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2398Term : pCheckTerm L2398W L2398Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2398TermPos : ∀ x ∈ L2398Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2398Ctx) L2398W_le L2398W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2398Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2398Shape pshapes_len)
    L2398Shape hpos hfoldPS L2398Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2398Bank {x : Fin 6 → ℝ} (hx : x ∈ L2398Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2398TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2399 -/

def L2399Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2399Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2399Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2399Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2399Cert : NLICert6 := mkRad2Cert L2399Lo L2399Hi L2399Cq L2399Wq

def L2399W : Fin 6 → PInt := rad2W L2399Cert

theorem L2399W_le : ∀ i, (L2399Cert.wq i).toQ ≤ (L2399W i).toQ := rad2W_le _

theorem L2399W_nonneg : ∀ i, 0 ≤ (L2399Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2399Wq i).toQ := by fin_cases i <;> norm_num [L2399Wq, QR.toQ]
  exact h

theorem L2399Shape : L2399Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2399Hlo : ∀ i, ((L2399Lo i).toQ : ℝ) ≤ ((L2399Cq i).toQ : ℝ) := by
  intro i
  have h : (L2399Lo i).toQ ≤ (L2399Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2399Hhi : ∀ i, ((L2399Cq i).toQ : ℝ) ≤ ((L2399Hi i).toQ : ℝ) := by
  intro i
  have h : (L2399Cq i).toQ ≤ (L2399Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2399Hwlo : ∀ i, ((L2399Cq i).toQ : ℝ) - ((L2399Lo i).toQ : ℝ) ≤ ((L2399Wq i).toQ : ℝ) := by
  intro i
  have h : (L2399Cq i).toQ - (L2399Lo i).toQ ≤ (L2399Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2399Hwhi : ∀ i, ((L2399Hi i).toQ : ℝ) - ((L2399Cq i).toQ : ℝ) ≤ ((L2399Wq i).toQ : ℝ) := by
  intro i
  have h : (L2399Hi i).toQ - (L2399Cq i).toQ ≤ (L2399Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2399Ctx : NLCtx L2399Cert :=
  mkCtx L2399Cert L2399Hlo L2399Hhi L2399Hwlo L2399Hwhi

/-- **The packed terminal accepts `L2399`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2399Term : pCheckTerm L2399W L2399Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2399TermPos : ∀ x ∈ L2399Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2399Ctx) L2399W_le L2399W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2399Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2399Shape pshapes_len)
    L2399Shape hpos hfoldPS L2399Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2399Bank {x : Fin 6 → ℝ} (hx : x ∈ L2399Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2399TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
