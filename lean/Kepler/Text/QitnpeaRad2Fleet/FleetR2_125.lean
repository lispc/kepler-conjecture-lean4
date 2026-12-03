/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_125 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2000 -/

def L2000Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2000Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2000Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2000Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2000Cert : NLICert6 := mkRad2Cert L2000Lo L2000Hi L2000Cq L2000Wq

def L2000W : Fin 6 → PInt := rad2W L2000Cert

theorem L2000W_le : ∀ i, (L2000Cert.wq i).toQ ≤ (L2000W i).toQ := rad2W_le _

theorem L2000W_nonneg : ∀ i, 0 ≤ (L2000Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2000Wq i).toQ := by fin_cases i <;> norm_num [L2000Wq, QR.toQ]
  exact h

theorem L2000Shape : L2000Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2000Hlo : ∀ i, ((L2000Lo i).toQ : ℝ) ≤ ((L2000Cq i).toQ : ℝ) := by
  intro i
  have h : (L2000Lo i).toQ ≤ (L2000Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2000Hhi : ∀ i, ((L2000Cq i).toQ : ℝ) ≤ ((L2000Hi i).toQ : ℝ) := by
  intro i
  have h : (L2000Cq i).toQ ≤ (L2000Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2000Hwlo : ∀ i, ((L2000Cq i).toQ : ℝ) - ((L2000Lo i).toQ : ℝ) ≤ ((L2000Wq i).toQ : ℝ) := by
  intro i
  have h : (L2000Cq i).toQ - (L2000Lo i).toQ ≤ (L2000Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2000Hwhi : ∀ i, ((L2000Hi i).toQ : ℝ) - ((L2000Cq i).toQ : ℝ) ≤ ((L2000Wq i).toQ : ℝ) := by
  intro i
  have h : (L2000Hi i).toQ - (L2000Cq i).toQ ≤ (L2000Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2000Ctx : NLCtx L2000Cert :=
  mkCtx L2000Cert L2000Hlo L2000Hhi L2000Hwlo L2000Hwhi

/-- **The packed terminal accepts `L2000`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2000Term : pCheckTerm L2000W L2000Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2000TermPos : ∀ x ∈ L2000Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2000Ctx) L2000W_le L2000W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2000Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2000Shape pshapes_len)
    L2000Shape hpos hfoldPS L2000Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2000Bank {x : Fin 6 → ℝ} (hx : x ∈ L2000Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2000TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2001 -/

def L2001Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2001Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2001Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2001Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2001Cert : NLICert6 := mkRad2Cert L2001Lo L2001Hi L2001Cq L2001Wq

def L2001W : Fin 6 → PInt := rad2W L2001Cert

theorem L2001W_le : ∀ i, (L2001Cert.wq i).toQ ≤ (L2001W i).toQ := rad2W_le _

theorem L2001W_nonneg : ∀ i, 0 ≤ (L2001Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2001Wq i).toQ := by fin_cases i <;> norm_num [L2001Wq, QR.toQ]
  exact h

theorem L2001Shape : L2001Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2001Hlo : ∀ i, ((L2001Lo i).toQ : ℝ) ≤ ((L2001Cq i).toQ : ℝ) := by
  intro i
  have h : (L2001Lo i).toQ ≤ (L2001Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2001Hhi : ∀ i, ((L2001Cq i).toQ : ℝ) ≤ ((L2001Hi i).toQ : ℝ) := by
  intro i
  have h : (L2001Cq i).toQ ≤ (L2001Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2001Hwlo : ∀ i, ((L2001Cq i).toQ : ℝ) - ((L2001Lo i).toQ : ℝ) ≤ ((L2001Wq i).toQ : ℝ) := by
  intro i
  have h : (L2001Cq i).toQ - (L2001Lo i).toQ ≤ (L2001Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2001Hwhi : ∀ i, ((L2001Hi i).toQ : ℝ) - ((L2001Cq i).toQ : ℝ) ≤ ((L2001Wq i).toQ : ℝ) := by
  intro i
  have h : (L2001Hi i).toQ - (L2001Cq i).toQ ≤ (L2001Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2001Ctx : NLCtx L2001Cert :=
  mkCtx L2001Cert L2001Hlo L2001Hhi L2001Hwlo L2001Hwhi

/-- **The packed terminal accepts `L2001`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2001Term : pCheckTerm L2001W L2001Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2001TermPos : ∀ x ∈ L2001Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2001Ctx) L2001W_le L2001W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2001Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2001Shape pshapes_len)
    L2001Shape hpos hfoldPS L2001Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2001Bank {x : Fin 6 → ℝ} (hx : x ∈ L2001Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2001TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2002 -/

def L2002Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L2002Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2002Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2002Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2002Cert : NLICert6 := mkRad2Cert L2002Lo L2002Hi L2002Cq L2002Wq

def L2002W : Fin 6 → PInt := rad2W L2002Cert

theorem L2002W_le : ∀ i, (L2002Cert.wq i).toQ ≤ (L2002W i).toQ := rad2W_le _

theorem L2002W_nonneg : ∀ i, 0 ≤ (L2002Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2002Wq i).toQ := by fin_cases i <;> norm_num [L2002Wq, QR.toQ]
  exact h

theorem L2002Shape : L2002Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2002Hlo : ∀ i, ((L2002Lo i).toQ : ℝ) ≤ ((L2002Cq i).toQ : ℝ) := by
  intro i
  have h : (L2002Lo i).toQ ≤ (L2002Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2002Hhi : ∀ i, ((L2002Cq i).toQ : ℝ) ≤ ((L2002Hi i).toQ : ℝ) := by
  intro i
  have h : (L2002Cq i).toQ ≤ (L2002Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2002Hwlo : ∀ i, ((L2002Cq i).toQ : ℝ) - ((L2002Lo i).toQ : ℝ) ≤ ((L2002Wq i).toQ : ℝ) := by
  intro i
  have h : (L2002Cq i).toQ - (L2002Lo i).toQ ≤ (L2002Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2002Hwhi : ∀ i, ((L2002Hi i).toQ : ℝ) - ((L2002Cq i).toQ : ℝ) ≤ ((L2002Wq i).toQ : ℝ) := by
  intro i
  have h : (L2002Hi i).toQ - (L2002Cq i).toQ ≤ (L2002Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2002Ctx : NLCtx L2002Cert :=
  mkCtx L2002Cert L2002Hlo L2002Hhi L2002Hwlo L2002Hwhi

/-- **The packed terminal accepts `L2002`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2002Term : pCheckTerm L2002W L2002Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2002TermPos : ∀ x ∈ L2002Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2002Ctx) L2002W_le L2002W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2002Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2002Shape pshapes_len)
    L2002Shape hpos hfoldPS L2002Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2002Bank {x : Fin 6 → ℝ} (hx : x ∈ L2002Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2002TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2003 -/

def L2003Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L2003Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2003Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2003Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2003Cert : NLICert6 := mkRad2Cert L2003Lo L2003Hi L2003Cq L2003Wq

def L2003W : Fin 6 → PInt := rad2W L2003Cert

theorem L2003W_le : ∀ i, (L2003Cert.wq i).toQ ≤ (L2003W i).toQ := rad2W_le _

theorem L2003W_nonneg : ∀ i, 0 ≤ (L2003Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2003Wq i).toQ := by fin_cases i <;> norm_num [L2003Wq, QR.toQ]
  exact h

theorem L2003Shape : L2003Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2003Hlo : ∀ i, ((L2003Lo i).toQ : ℝ) ≤ ((L2003Cq i).toQ : ℝ) := by
  intro i
  have h : (L2003Lo i).toQ ≤ (L2003Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2003Hhi : ∀ i, ((L2003Cq i).toQ : ℝ) ≤ ((L2003Hi i).toQ : ℝ) := by
  intro i
  have h : (L2003Cq i).toQ ≤ (L2003Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2003Hwlo : ∀ i, ((L2003Cq i).toQ : ℝ) - ((L2003Lo i).toQ : ℝ) ≤ ((L2003Wq i).toQ : ℝ) := by
  intro i
  have h : (L2003Cq i).toQ - (L2003Lo i).toQ ≤ (L2003Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2003Hwhi : ∀ i, ((L2003Hi i).toQ : ℝ) - ((L2003Cq i).toQ : ℝ) ≤ ((L2003Wq i).toQ : ℝ) := by
  intro i
  have h : (L2003Hi i).toQ - (L2003Cq i).toQ ≤ (L2003Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2003Ctx : NLCtx L2003Cert :=
  mkCtx L2003Cert L2003Hlo L2003Hhi L2003Hwlo L2003Hwhi

/-- **The packed terminal accepts `L2003`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2003Term : pCheckTerm L2003W L2003Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2003TermPos : ∀ x ∈ L2003Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2003Ctx) L2003W_le L2003W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2003Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2003Shape pshapes_len)
    L2003Shape hpos hfoldPS L2003Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2003Bank {x : Fin 6 → ℝ} (hx : x ∈ L2003Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2003TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2004 -/

def L2004Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L2004Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2004Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2004Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2004Cert : NLICert6 := mkRad2Cert L2004Lo L2004Hi L2004Cq L2004Wq

def L2004W : Fin 6 → PInt := rad2W L2004Cert

theorem L2004W_le : ∀ i, (L2004Cert.wq i).toQ ≤ (L2004W i).toQ := rad2W_le _

theorem L2004W_nonneg : ∀ i, 0 ≤ (L2004Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2004Wq i).toQ := by fin_cases i <;> norm_num [L2004Wq, QR.toQ]
  exact h

theorem L2004Shape : L2004Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2004Hlo : ∀ i, ((L2004Lo i).toQ : ℝ) ≤ ((L2004Cq i).toQ : ℝ) := by
  intro i
  have h : (L2004Lo i).toQ ≤ (L2004Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2004Hhi : ∀ i, ((L2004Cq i).toQ : ℝ) ≤ ((L2004Hi i).toQ : ℝ) := by
  intro i
  have h : (L2004Cq i).toQ ≤ (L2004Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2004Hwlo : ∀ i, ((L2004Cq i).toQ : ℝ) - ((L2004Lo i).toQ : ℝ) ≤ ((L2004Wq i).toQ : ℝ) := by
  intro i
  have h : (L2004Cq i).toQ - (L2004Lo i).toQ ≤ (L2004Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2004Hwhi : ∀ i, ((L2004Hi i).toQ : ℝ) - ((L2004Cq i).toQ : ℝ) ≤ ((L2004Wq i).toQ : ℝ) := by
  intro i
  have h : (L2004Hi i).toQ - (L2004Cq i).toQ ≤ (L2004Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2004Ctx : NLCtx L2004Cert :=
  mkCtx L2004Cert L2004Hlo L2004Hhi L2004Hwlo L2004Hwhi

/-- **The packed terminal accepts `L2004`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2004Term : pCheckTerm L2004W L2004Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2004TermPos : ∀ x ∈ L2004Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2004Ctx) L2004W_le L2004W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2004Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2004Shape pshapes_len)
    L2004Shape hpos hfoldPS L2004Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2004Bank {x : Fin 6 → ℝ} (hx : x ∈ L2004Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2004TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2005 -/

def L2005Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L2005Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2005Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2005Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2005Cert : NLICert6 := mkRad2Cert L2005Lo L2005Hi L2005Cq L2005Wq

def L2005W : Fin 6 → PInt := rad2W L2005Cert

theorem L2005W_le : ∀ i, (L2005Cert.wq i).toQ ≤ (L2005W i).toQ := rad2W_le _

theorem L2005W_nonneg : ∀ i, 0 ≤ (L2005Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2005Wq i).toQ := by fin_cases i <;> norm_num [L2005Wq, QR.toQ]
  exact h

theorem L2005Shape : L2005Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2005Hlo : ∀ i, ((L2005Lo i).toQ : ℝ) ≤ ((L2005Cq i).toQ : ℝ) := by
  intro i
  have h : (L2005Lo i).toQ ≤ (L2005Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2005Hhi : ∀ i, ((L2005Cq i).toQ : ℝ) ≤ ((L2005Hi i).toQ : ℝ) := by
  intro i
  have h : (L2005Cq i).toQ ≤ (L2005Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2005Hwlo : ∀ i, ((L2005Cq i).toQ : ℝ) - ((L2005Lo i).toQ : ℝ) ≤ ((L2005Wq i).toQ : ℝ) := by
  intro i
  have h : (L2005Cq i).toQ - (L2005Lo i).toQ ≤ (L2005Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2005Hwhi : ∀ i, ((L2005Hi i).toQ : ℝ) - ((L2005Cq i).toQ : ℝ) ≤ ((L2005Wq i).toQ : ℝ) := by
  intro i
  have h : (L2005Hi i).toQ - (L2005Cq i).toQ ≤ (L2005Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2005Ctx : NLCtx L2005Cert :=
  mkCtx L2005Cert L2005Hlo L2005Hhi L2005Hwlo L2005Hwhi

/-- **The packed terminal accepts `L2005`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2005Term : pCheckTerm L2005W L2005Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2005TermPos : ∀ x ∈ L2005Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2005Ctx) L2005W_le L2005W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2005Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2005Shape pshapes_len)
    L2005Shape hpos hfoldPS L2005Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2005Bank {x : Fin 6 → ℝ} (hx : x ∈ L2005Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2005TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2006 -/

def L2006Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L2006Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2006Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2006Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2006Cert : NLICert6 := mkRad2Cert L2006Lo L2006Hi L2006Cq L2006Wq

def L2006W : Fin 6 → PInt := rad2W L2006Cert

theorem L2006W_le : ∀ i, (L2006Cert.wq i).toQ ≤ (L2006W i).toQ := rad2W_le _

theorem L2006W_nonneg : ∀ i, 0 ≤ (L2006Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2006Wq i).toQ := by fin_cases i <;> norm_num [L2006Wq, QR.toQ]
  exact h

theorem L2006Shape : L2006Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2006Hlo : ∀ i, ((L2006Lo i).toQ : ℝ) ≤ ((L2006Cq i).toQ : ℝ) := by
  intro i
  have h : (L2006Lo i).toQ ≤ (L2006Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2006Hhi : ∀ i, ((L2006Cq i).toQ : ℝ) ≤ ((L2006Hi i).toQ : ℝ) := by
  intro i
  have h : (L2006Cq i).toQ ≤ (L2006Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2006Hwlo : ∀ i, ((L2006Cq i).toQ : ℝ) - ((L2006Lo i).toQ : ℝ) ≤ ((L2006Wq i).toQ : ℝ) := by
  intro i
  have h : (L2006Cq i).toQ - (L2006Lo i).toQ ≤ (L2006Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2006Hwhi : ∀ i, ((L2006Hi i).toQ : ℝ) - ((L2006Cq i).toQ : ℝ) ≤ ((L2006Wq i).toQ : ℝ) := by
  intro i
  have h : (L2006Hi i).toQ - (L2006Cq i).toQ ≤ (L2006Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2006Ctx : NLCtx L2006Cert :=
  mkCtx L2006Cert L2006Hlo L2006Hhi L2006Hwlo L2006Hwhi

/-- **The packed terminal accepts `L2006`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2006Term : pCheckTerm L2006W L2006Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2006TermPos : ∀ x ∈ L2006Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2006Ctx) L2006W_le L2006W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2006Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2006Shape pshapes_len)
    L2006Shape hpos hfoldPS L2006Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2006Bank {x : Fin 6 → ℝ} (hx : x ∈ L2006Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2006TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2007 -/

def L2007Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2007Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2007Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2007Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2007Cert : NLICert6 := mkRad2Cert L2007Lo L2007Hi L2007Cq L2007Wq

def L2007W : Fin 6 → PInt := rad2W L2007Cert

theorem L2007W_le : ∀ i, (L2007Cert.wq i).toQ ≤ (L2007W i).toQ := rad2W_le _

theorem L2007W_nonneg : ∀ i, 0 ≤ (L2007Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2007Wq i).toQ := by fin_cases i <;> norm_num [L2007Wq, QR.toQ]
  exact h

theorem L2007Shape : L2007Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2007Hlo : ∀ i, ((L2007Lo i).toQ : ℝ) ≤ ((L2007Cq i).toQ : ℝ) := by
  intro i
  have h : (L2007Lo i).toQ ≤ (L2007Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2007Hhi : ∀ i, ((L2007Cq i).toQ : ℝ) ≤ ((L2007Hi i).toQ : ℝ) := by
  intro i
  have h : (L2007Cq i).toQ ≤ (L2007Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2007Hwlo : ∀ i, ((L2007Cq i).toQ : ℝ) - ((L2007Lo i).toQ : ℝ) ≤ ((L2007Wq i).toQ : ℝ) := by
  intro i
  have h : (L2007Cq i).toQ - (L2007Lo i).toQ ≤ (L2007Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2007Hwhi : ∀ i, ((L2007Hi i).toQ : ℝ) - ((L2007Cq i).toQ : ℝ) ≤ ((L2007Wq i).toQ : ℝ) := by
  intro i
  have h : (L2007Hi i).toQ - (L2007Cq i).toQ ≤ (L2007Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2007Ctx : NLCtx L2007Cert :=
  mkCtx L2007Cert L2007Hlo L2007Hhi L2007Hwlo L2007Hwhi

/-- **The packed terminal accepts `L2007`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2007Term : pCheckTerm L2007W L2007Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2007TermPos : ∀ x ∈ L2007Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2007Ctx) L2007W_le L2007W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2007Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2007Shape pshapes_len)
    L2007Shape hpos hfoldPS L2007Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2007Bank {x : Fin 6 → ℝ} (hx : x ∈ L2007Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2007TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2008 -/

def L2008Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2008Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2008Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2008Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2008Cert : NLICert6 := mkRad2Cert L2008Lo L2008Hi L2008Cq L2008Wq

def L2008W : Fin 6 → PInt := rad2W L2008Cert

theorem L2008W_le : ∀ i, (L2008Cert.wq i).toQ ≤ (L2008W i).toQ := rad2W_le _

theorem L2008W_nonneg : ∀ i, 0 ≤ (L2008Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2008Wq i).toQ := by fin_cases i <;> norm_num [L2008Wq, QR.toQ]
  exact h

theorem L2008Shape : L2008Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2008Hlo : ∀ i, ((L2008Lo i).toQ : ℝ) ≤ ((L2008Cq i).toQ : ℝ) := by
  intro i
  have h : (L2008Lo i).toQ ≤ (L2008Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2008Hhi : ∀ i, ((L2008Cq i).toQ : ℝ) ≤ ((L2008Hi i).toQ : ℝ) := by
  intro i
  have h : (L2008Cq i).toQ ≤ (L2008Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2008Hwlo : ∀ i, ((L2008Cq i).toQ : ℝ) - ((L2008Lo i).toQ : ℝ) ≤ ((L2008Wq i).toQ : ℝ) := by
  intro i
  have h : (L2008Cq i).toQ - (L2008Lo i).toQ ≤ (L2008Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2008Hwhi : ∀ i, ((L2008Hi i).toQ : ℝ) - ((L2008Cq i).toQ : ℝ) ≤ ((L2008Wq i).toQ : ℝ) := by
  intro i
  have h : (L2008Hi i).toQ - (L2008Cq i).toQ ≤ (L2008Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2008Ctx : NLCtx L2008Cert :=
  mkCtx L2008Cert L2008Hlo L2008Hhi L2008Hwlo L2008Hwhi

/-- **The packed terminal accepts `L2008`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2008Term : pCheckTerm L2008W L2008Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2008TermPos : ∀ x ∈ L2008Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2008Ctx) L2008W_le L2008W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2008Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2008Shape pshapes_len)
    L2008Shape hpos hfoldPS L2008Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2008Bank {x : Fin 6 → ℝ} (hx : x ∈ L2008Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2008TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2009 -/

def L2009Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2009Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2009Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2009Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2009Cert : NLICert6 := mkRad2Cert L2009Lo L2009Hi L2009Cq L2009Wq

def L2009W : Fin 6 → PInt := rad2W L2009Cert

theorem L2009W_le : ∀ i, (L2009Cert.wq i).toQ ≤ (L2009W i).toQ := rad2W_le _

theorem L2009W_nonneg : ∀ i, 0 ≤ (L2009Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2009Wq i).toQ := by fin_cases i <;> norm_num [L2009Wq, QR.toQ]
  exact h

theorem L2009Shape : L2009Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2009Hlo : ∀ i, ((L2009Lo i).toQ : ℝ) ≤ ((L2009Cq i).toQ : ℝ) := by
  intro i
  have h : (L2009Lo i).toQ ≤ (L2009Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2009Hhi : ∀ i, ((L2009Cq i).toQ : ℝ) ≤ ((L2009Hi i).toQ : ℝ) := by
  intro i
  have h : (L2009Cq i).toQ ≤ (L2009Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2009Hwlo : ∀ i, ((L2009Cq i).toQ : ℝ) - ((L2009Lo i).toQ : ℝ) ≤ ((L2009Wq i).toQ : ℝ) := by
  intro i
  have h : (L2009Cq i).toQ - (L2009Lo i).toQ ≤ (L2009Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2009Hwhi : ∀ i, ((L2009Hi i).toQ : ℝ) - ((L2009Cq i).toQ : ℝ) ≤ ((L2009Wq i).toQ : ℝ) := by
  intro i
  have h : (L2009Hi i).toQ - (L2009Cq i).toQ ≤ (L2009Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2009Ctx : NLCtx L2009Cert :=
  mkCtx L2009Cert L2009Hlo L2009Hhi L2009Hwlo L2009Hwhi

/-- **The packed terminal accepts `L2009`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2009Term : pCheckTerm L2009W L2009Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2009TermPos : ∀ x ∈ L2009Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2009Ctx) L2009W_le L2009W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2009Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2009Shape pshapes_len)
    L2009Shape hpos hfoldPS L2009Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2009Bank {x : Fin 6 → ℝ} (hx : x ∈ L2009Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2009TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2010 -/

def L2010Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2010Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2010Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2010Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2010Cert : NLICert6 := mkRad2Cert L2010Lo L2010Hi L2010Cq L2010Wq

def L2010W : Fin 6 → PInt := rad2W L2010Cert

theorem L2010W_le : ∀ i, (L2010Cert.wq i).toQ ≤ (L2010W i).toQ := rad2W_le _

theorem L2010W_nonneg : ∀ i, 0 ≤ (L2010Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2010Wq i).toQ := by fin_cases i <;> norm_num [L2010Wq, QR.toQ]
  exact h

theorem L2010Shape : L2010Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2010Hlo : ∀ i, ((L2010Lo i).toQ : ℝ) ≤ ((L2010Cq i).toQ : ℝ) := by
  intro i
  have h : (L2010Lo i).toQ ≤ (L2010Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2010Hhi : ∀ i, ((L2010Cq i).toQ : ℝ) ≤ ((L2010Hi i).toQ : ℝ) := by
  intro i
  have h : (L2010Cq i).toQ ≤ (L2010Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2010Hwlo : ∀ i, ((L2010Cq i).toQ : ℝ) - ((L2010Lo i).toQ : ℝ) ≤ ((L2010Wq i).toQ : ℝ) := by
  intro i
  have h : (L2010Cq i).toQ - (L2010Lo i).toQ ≤ (L2010Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2010Hwhi : ∀ i, ((L2010Hi i).toQ : ℝ) - ((L2010Cq i).toQ : ℝ) ≤ ((L2010Wq i).toQ : ℝ) := by
  intro i
  have h : (L2010Hi i).toQ - (L2010Cq i).toQ ≤ (L2010Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2010Ctx : NLCtx L2010Cert :=
  mkCtx L2010Cert L2010Hlo L2010Hhi L2010Hwlo L2010Hwhi

/-- **The packed terminal accepts `L2010`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2010Term : pCheckTerm L2010W L2010Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2010TermPos : ∀ x ∈ L2010Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2010Ctx) L2010W_le L2010W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2010Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2010Shape pshapes_len)
    L2010Shape hpos hfoldPS L2010Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2010Bank {x : Fin 6 → ℝ} (hx : x ∈ L2010Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2010TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2011 -/

def L2011Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L2011Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2011Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2011Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2011Cert : NLICert6 := mkRad2Cert L2011Lo L2011Hi L2011Cq L2011Wq

def L2011W : Fin 6 → PInt := rad2W L2011Cert

theorem L2011W_le : ∀ i, (L2011Cert.wq i).toQ ≤ (L2011W i).toQ := rad2W_le _

theorem L2011W_nonneg : ∀ i, 0 ≤ (L2011Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2011Wq i).toQ := by fin_cases i <;> norm_num [L2011Wq, QR.toQ]
  exact h

theorem L2011Shape : L2011Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2011Hlo : ∀ i, ((L2011Lo i).toQ : ℝ) ≤ ((L2011Cq i).toQ : ℝ) := by
  intro i
  have h : (L2011Lo i).toQ ≤ (L2011Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2011Hhi : ∀ i, ((L2011Cq i).toQ : ℝ) ≤ ((L2011Hi i).toQ : ℝ) := by
  intro i
  have h : (L2011Cq i).toQ ≤ (L2011Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2011Hwlo : ∀ i, ((L2011Cq i).toQ : ℝ) - ((L2011Lo i).toQ : ℝ) ≤ ((L2011Wq i).toQ : ℝ) := by
  intro i
  have h : (L2011Cq i).toQ - (L2011Lo i).toQ ≤ (L2011Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2011Hwhi : ∀ i, ((L2011Hi i).toQ : ℝ) - ((L2011Cq i).toQ : ℝ) ≤ ((L2011Wq i).toQ : ℝ) := by
  intro i
  have h : (L2011Hi i).toQ - (L2011Cq i).toQ ≤ (L2011Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2011Ctx : NLCtx L2011Cert :=
  mkCtx L2011Cert L2011Hlo L2011Hhi L2011Hwlo L2011Hwhi

/-- **The packed terminal accepts `L2011`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2011Term : pCheckTerm L2011W L2011Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2011TermPos : ∀ x ∈ L2011Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2011Ctx) L2011W_le L2011W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2011Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2011Shape pshapes_len)
    L2011Shape hpos hfoldPS L2011Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2011Bank {x : Fin 6 → ℝ} (hx : x ∈ L2011Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2011TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2012 -/

def L2012Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L2012Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2012Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2012Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2012Cert : NLICert6 := mkRad2Cert L2012Lo L2012Hi L2012Cq L2012Wq

def L2012W : Fin 6 → PInt := rad2W L2012Cert

theorem L2012W_le : ∀ i, (L2012Cert.wq i).toQ ≤ (L2012W i).toQ := rad2W_le _

theorem L2012W_nonneg : ∀ i, 0 ≤ (L2012Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2012Wq i).toQ := by fin_cases i <;> norm_num [L2012Wq, QR.toQ]
  exact h

theorem L2012Shape : L2012Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2012Hlo : ∀ i, ((L2012Lo i).toQ : ℝ) ≤ ((L2012Cq i).toQ : ℝ) := by
  intro i
  have h : (L2012Lo i).toQ ≤ (L2012Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2012Hhi : ∀ i, ((L2012Cq i).toQ : ℝ) ≤ ((L2012Hi i).toQ : ℝ) := by
  intro i
  have h : (L2012Cq i).toQ ≤ (L2012Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2012Hwlo : ∀ i, ((L2012Cq i).toQ : ℝ) - ((L2012Lo i).toQ : ℝ) ≤ ((L2012Wq i).toQ : ℝ) := by
  intro i
  have h : (L2012Cq i).toQ - (L2012Lo i).toQ ≤ (L2012Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2012Hwhi : ∀ i, ((L2012Hi i).toQ : ℝ) - ((L2012Cq i).toQ : ℝ) ≤ ((L2012Wq i).toQ : ℝ) := by
  intro i
  have h : (L2012Hi i).toQ - (L2012Cq i).toQ ≤ (L2012Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2012Ctx : NLCtx L2012Cert :=
  mkCtx L2012Cert L2012Hlo L2012Hhi L2012Hwlo L2012Hwhi

/-- **The packed terminal accepts `L2012`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2012Term : pCheckTerm L2012W L2012Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2012TermPos : ∀ x ∈ L2012Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2012Ctx) L2012W_le L2012W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2012Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2012Shape pshapes_len)
    L2012Shape hpos hfoldPS L2012Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2012Bank {x : Fin 6 → ℝ} (hx : x ∈ L2012Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2012TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2013 -/

def L2013Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L2013Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2013Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2013Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2013Cert : NLICert6 := mkRad2Cert L2013Lo L2013Hi L2013Cq L2013Wq

def L2013W : Fin 6 → PInt := rad2W L2013Cert

theorem L2013W_le : ∀ i, (L2013Cert.wq i).toQ ≤ (L2013W i).toQ := rad2W_le _

theorem L2013W_nonneg : ∀ i, 0 ≤ (L2013Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2013Wq i).toQ := by fin_cases i <;> norm_num [L2013Wq, QR.toQ]
  exact h

theorem L2013Shape : L2013Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2013Hlo : ∀ i, ((L2013Lo i).toQ : ℝ) ≤ ((L2013Cq i).toQ : ℝ) := by
  intro i
  have h : (L2013Lo i).toQ ≤ (L2013Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2013Hhi : ∀ i, ((L2013Cq i).toQ : ℝ) ≤ ((L2013Hi i).toQ : ℝ) := by
  intro i
  have h : (L2013Cq i).toQ ≤ (L2013Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2013Hwlo : ∀ i, ((L2013Cq i).toQ : ℝ) - ((L2013Lo i).toQ : ℝ) ≤ ((L2013Wq i).toQ : ℝ) := by
  intro i
  have h : (L2013Cq i).toQ - (L2013Lo i).toQ ≤ (L2013Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2013Hwhi : ∀ i, ((L2013Hi i).toQ : ℝ) - ((L2013Cq i).toQ : ℝ) ≤ ((L2013Wq i).toQ : ℝ) := by
  intro i
  have h : (L2013Hi i).toQ - (L2013Cq i).toQ ≤ (L2013Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2013Ctx : NLCtx L2013Cert :=
  mkCtx L2013Cert L2013Hlo L2013Hhi L2013Hwlo L2013Hwhi

/-- **The packed terminal accepts `L2013`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2013Term : pCheckTerm L2013W L2013Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2013TermPos : ∀ x ∈ L2013Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2013Ctx) L2013W_le L2013W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2013Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2013Shape pshapes_len)
    L2013Shape hpos hfoldPS L2013Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2013Bank {x : Fin 6 → ℝ} (hx : x ∈ L2013Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2013TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2014 -/

def L2014Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L2014Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2014Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2014Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2014Cert : NLICert6 := mkRad2Cert L2014Lo L2014Hi L2014Cq L2014Wq

def L2014W : Fin 6 → PInt := rad2W L2014Cert

theorem L2014W_le : ∀ i, (L2014Cert.wq i).toQ ≤ (L2014W i).toQ := rad2W_le _

theorem L2014W_nonneg : ∀ i, 0 ≤ (L2014Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2014Wq i).toQ := by fin_cases i <;> norm_num [L2014Wq, QR.toQ]
  exact h

theorem L2014Shape : L2014Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2014Hlo : ∀ i, ((L2014Lo i).toQ : ℝ) ≤ ((L2014Cq i).toQ : ℝ) := by
  intro i
  have h : (L2014Lo i).toQ ≤ (L2014Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2014Hhi : ∀ i, ((L2014Cq i).toQ : ℝ) ≤ ((L2014Hi i).toQ : ℝ) := by
  intro i
  have h : (L2014Cq i).toQ ≤ (L2014Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2014Hwlo : ∀ i, ((L2014Cq i).toQ : ℝ) - ((L2014Lo i).toQ : ℝ) ≤ ((L2014Wq i).toQ : ℝ) := by
  intro i
  have h : (L2014Cq i).toQ - (L2014Lo i).toQ ≤ (L2014Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2014Hwhi : ∀ i, ((L2014Hi i).toQ : ℝ) - ((L2014Cq i).toQ : ℝ) ≤ ((L2014Wq i).toQ : ℝ) := by
  intro i
  have h : (L2014Hi i).toQ - (L2014Cq i).toQ ≤ (L2014Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2014Ctx : NLCtx L2014Cert :=
  mkCtx L2014Cert L2014Hlo L2014Hhi L2014Hwlo L2014Hwhi

/-- **The packed terminal accepts `L2014`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2014Term : pCheckTerm L2014W L2014Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2014TermPos : ∀ x ∈ L2014Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2014Ctx) L2014W_le L2014W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2014Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2014Shape pshapes_len)
    L2014Shape hpos hfoldPS L2014Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2014Bank {x : Fin 6 → ℝ} (hx : x ∈ L2014Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2014TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2015 -/

def L2015Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L2015Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2015Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2015Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2015Cert : NLICert6 := mkRad2Cert L2015Lo L2015Hi L2015Cq L2015Wq

def L2015W : Fin 6 → PInt := rad2W L2015Cert

theorem L2015W_le : ∀ i, (L2015Cert.wq i).toQ ≤ (L2015W i).toQ := rad2W_le _

theorem L2015W_nonneg : ∀ i, 0 ≤ (L2015Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2015Wq i).toQ := by fin_cases i <;> norm_num [L2015Wq, QR.toQ]
  exact h

theorem L2015Shape : L2015Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2015Hlo : ∀ i, ((L2015Lo i).toQ : ℝ) ≤ ((L2015Cq i).toQ : ℝ) := by
  intro i
  have h : (L2015Lo i).toQ ≤ (L2015Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2015Hhi : ∀ i, ((L2015Cq i).toQ : ℝ) ≤ ((L2015Hi i).toQ : ℝ) := by
  intro i
  have h : (L2015Cq i).toQ ≤ (L2015Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2015Hwlo : ∀ i, ((L2015Cq i).toQ : ℝ) - ((L2015Lo i).toQ : ℝ) ≤ ((L2015Wq i).toQ : ℝ) := by
  intro i
  have h : (L2015Cq i).toQ - (L2015Lo i).toQ ≤ (L2015Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2015Hwhi : ∀ i, ((L2015Hi i).toQ : ℝ) - ((L2015Cq i).toQ : ℝ) ≤ ((L2015Wq i).toQ : ℝ) := by
  intro i
  have h : (L2015Hi i).toQ - (L2015Cq i).toQ ≤ (L2015Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2015Ctx : NLCtx L2015Cert :=
  mkCtx L2015Cert L2015Hlo L2015Hhi L2015Hwlo L2015Hwhi

/-- **The packed terminal accepts `L2015`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2015Term : pCheckTerm L2015W L2015Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2015TermPos : ∀ x ∈ L2015Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2015Ctx) L2015W_le L2015W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2015Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2015Shape pshapes_len)
    L2015Shape hpos hfoldPS L2015Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2015Bank {x : Fin 6 → ℝ} (hx : x ∈ L2015Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2015TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
