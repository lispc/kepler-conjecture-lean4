/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_219 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3504 -/

def L3504Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3504Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(58691 : Int), 24999⟩]
def L3504Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L3504Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3504Cert : NLICert6 := mkRad2Cert L3504Lo L3504Hi L3504Cq L3504Wq

def L3504W : Fin 6 → PInt := rad2W L3504Cert

theorem L3504W_le : ∀ i, (L3504Cert.wq i).toQ ≤ (L3504W i).toQ := rad2W_le _

theorem L3504W_nonneg : ∀ i, 0 ≤ (L3504Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3504Wq i).toQ := by fin_cases i <;> norm_num [L3504Wq, QR.toQ]
  exact h

theorem L3504Shape : L3504Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3504Hlo : ∀ i, ((L3504Lo i).toQ : ℝ) ≤ ((L3504Cq i).toQ : ℝ) := by
  intro i
  have h : (L3504Lo i).toQ ≤ (L3504Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3504Hhi : ∀ i, ((L3504Cq i).toQ : ℝ) ≤ ((L3504Hi i).toQ : ℝ) := by
  intro i
  have h : (L3504Cq i).toQ ≤ (L3504Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3504Hwlo : ∀ i, ((L3504Cq i).toQ : ℝ) - ((L3504Lo i).toQ : ℝ) ≤ ((L3504Wq i).toQ : ℝ) := by
  intro i
  have h : (L3504Cq i).toQ - (L3504Lo i).toQ ≤ (L3504Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3504Hwhi : ∀ i, ((L3504Hi i).toQ : ℝ) - ((L3504Cq i).toQ : ℝ) ≤ ((L3504Wq i).toQ : ℝ) := by
  intro i
  have h : (L3504Hi i).toQ - (L3504Cq i).toQ ≤ (L3504Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3504Ctx : NLCtx L3504Cert :=
  mkCtx L3504Cert L3504Hlo L3504Hhi L3504Hwlo L3504Hwhi

/-- **The packed terminal accepts `L3504`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3504Term : pCheckTerm L3504W L3504Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3504TermPos : ∀ x ∈ L3504Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3504Ctx) L3504W_le L3504W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3504Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3504Shape pshapes_len)
    L3504Shape hpos hfoldPS L3504Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3504Bank {x : Fin 6 → ℝ} (hx : x ∈ L3504Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3504TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3505 -/

def L3505Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def L3505Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3505Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L3505Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3505Cert : NLICert6 := mkRad2Cert L3505Lo L3505Hi L3505Cq L3505Wq

def L3505W : Fin 6 → PInt := rad2W L3505Cert

theorem L3505W_le : ∀ i, (L3505Cert.wq i).toQ ≤ (L3505W i).toQ := rad2W_le _

theorem L3505W_nonneg : ∀ i, 0 ≤ (L3505Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3505Wq i).toQ := by fin_cases i <;> norm_num [L3505Wq, QR.toQ]
  exact h

theorem L3505Shape : L3505Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3505Hlo : ∀ i, ((L3505Lo i).toQ : ℝ) ≤ ((L3505Cq i).toQ : ℝ) := by
  intro i
  have h : (L3505Lo i).toQ ≤ (L3505Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3505Hhi : ∀ i, ((L3505Cq i).toQ : ℝ) ≤ ((L3505Hi i).toQ : ℝ) := by
  intro i
  have h : (L3505Cq i).toQ ≤ (L3505Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3505Hwlo : ∀ i, ((L3505Cq i).toQ : ℝ) - ((L3505Lo i).toQ : ℝ) ≤ ((L3505Wq i).toQ : ℝ) := by
  intro i
  have h : (L3505Cq i).toQ - (L3505Lo i).toQ ≤ (L3505Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3505Hwhi : ∀ i, ((L3505Hi i).toQ : ℝ) - ((L3505Cq i).toQ : ℝ) ≤ ((L3505Wq i).toQ : ℝ) := by
  intro i
  have h : (L3505Hi i).toQ - (L3505Cq i).toQ ≤ (L3505Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3505Ctx : NLCtx L3505Cert :=
  mkCtx L3505Cert L3505Hlo L3505Hhi L3505Hwlo L3505Hwhi

/-- **The packed terminal accepts `L3505`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3505Term : pCheckTerm L3505W L3505Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3505TermPos : ∀ x ∈ L3505Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3505Ctx) L3505W_le L3505W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3505Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3505Shape pshapes_len)
    L3505Shape hpos hfoldPS L3505Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3505Bank {x : Fin 6 → ℝ} (hx : x ∈ L3505Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3505TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3506 -/

def L3506Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3506Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def L3506Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L3506Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3506Cert : NLICert6 := mkRad2Cert L3506Lo L3506Hi L3506Cq L3506Wq

def L3506W : Fin 6 → PInt := rad2W L3506Cert

theorem L3506W_le : ∀ i, (L3506Cert.wq i).toQ ≤ (L3506W i).toQ := rad2W_le _

theorem L3506W_nonneg : ∀ i, 0 ≤ (L3506Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3506Wq i).toQ := by fin_cases i <;> norm_num [L3506Wq, QR.toQ]
  exact h

theorem L3506Shape : L3506Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3506Hlo : ∀ i, ((L3506Lo i).toQ : ℝ) ≤ ((L3506Cq i).toQ : ℝ) := by
  intro i
  have h : (L3506Lo i).toQ ≤ (L3506Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3506Hhi : ∀ i, ((L3506Cq i).toQ : ℝ) ≤ ((L3506Hi i).toQ : ℝ) := by
  intro i
  have h : (L3506Cq i).toQ ≤ (L3506Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3506Hwlo : ∀ i, ((L3506Cq i).toQ : ℝ) - ((L3506Lo i).toQ : ℝ) ≤ ((L3506Wq i).toQ : ℝ) := by
  intro i
  have h : (L3506Cq i).toQ - (L3506Lo i).toQ ≤ (L3506Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3506Hwhi : ∀ i, ((L3506Hi i).toQ : ℝ) - ((L3506Cq i).toQ : ℝ) ≤ ((L3506Wq i).toQ : ℝ) := by
  intro i
  have h : (L3506Hi i).toQ - (L3506Cq i).toQ ≤ (L3506Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3506Ctx : NLCtx L3506Cert :=
  mkCtx L3506Cert L3506Hlo L3506Hhi L3506Hwlo L3506Hwhi

/-- **The packed terminal accepts `L3506`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3506Term : pCheckTerm L3506W L3506Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3506TermPos : ∀ x ∈ L3506Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3506Ctx) L3506W_le L3506W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3506Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3506Shape pshapes_len)
    L3506Shape hpos hfoldPS L3506Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3506Bank {x : Fin 6 → ℝ} (hx : x ∈ L3506Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3506TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3507 -/

def L3507Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3507Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3507Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L3507Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3507Cert : NLICert6 := mkRad2Cert L3507Lo L3507Hi L3507Cq L3507Wq

def L3507W : Fin 6 → PInt := rad2W L3507Cert

theorem L3507W_le : ∀ i, (L3507Cert.wq i).toQ ≤ (L3507W i).toQ := rad2W_le _

theorem L3507W_nonneg : ∀ i, 0 ≤ (L3507Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3507Wq i).toQ := by fin_cases i <;> norm_num [L3507Wq, QR.toQ]
  exact h

theorem L3507Shape : L3507Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3507Hlo : ∀ i, ((L3507Lo i).toQ : ℝ) ≤ ((L3507Cq i).toQ : ℝ) := by
  intro i
  have h : (L3507Lo i).toQ ≤ (L3507Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3507Hhi : ∀ i, ((L3507Cq i).toQ : ℝ) ≤ ((L3507Hi i).toQ : ℝ) := by
  intro i
  have h : (L3507Cq i).toQ ≤ (L3507Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3507Hwlo : ∀ i, ((L3507Cq i).toQ : ℝ) - ((L3507Lo i).toQ : ℝ) ≤ ((L3507Wq i).toQ : ℝ) := by
  intro i
  have h : (L3507Cq i).toQ - (L3507Lo i).toQ ≤ (L3507Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3507Hwhi : ∀ i, ((L3507Hi i).toQ : ℝ) - ((L3507Cq i).toQ : ℝ) ≤ ((L3507Wq i).toQ : ℝ) := by
  intro i
  have h : (L3507Hi i).toQ - (L3507Cq i).toQ ≤ (L3507Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3507Ctx : NLCtx L3507Cert :=
  mkCtx L3507Cert L3507Hlo L3507Hhi L3507Hwlo L3507Hwhi

/-- **The packed terminal accepts `L3507`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3507Term : pCheckTerm L3507W L3507Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3507TermPos : ∀ x ∈ L3507Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3507Ctx) L3507W_le L3507W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3507Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3507Shape pshapes_len)
    L3507Shape hpos hfoldPS L3507Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3507Bank {x : Fin 6 → ℝ} (hx : x ∈ L3507Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3507TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3508 -/

def L3508Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3508Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3508Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3508Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3508Cert : NLICert6 := mkRad2Cert L3508Lo L3508Hi L3508Cq L3508Wq

def L3508W : Fin 6 → PInt := rad2W L3508Cert

theorem L3508W_le : ∀ i, (L3508Cert.wq i).toQ ≤ (L3508W i).toQ := rad2W_le _

theorem L3508W_nonneg : ∀ i, 0 ≤ (L3508Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3508Wq i).toQ := by fin_cases i <;> norm_num [L3508Wq, QR.toQ]
  exact h

theorem L3508Shape : L3508Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3508Hlo : ∀ i, ((L3508Lo i).toQ : ℝ) ≤ ((L3508Cq i).toQ : ℝ) := by
  intro i
  have h : (L3508Lo i).toQ ≤ (L3508Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3508Hhi : ∀ i, ((L3508Cq i).toQ : ℝ) ≤ ((L3508Hi i).toQ : ℝ) := by
  intro i
  have h : (L3508Cq i).toQ ≤ (L3508Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3508Hwlo : ∀ i, ((L3508Cq i).toQ : ℝ) - ((L3508Lo i).toQ : ℝ) ≤ ((L3508Wq i).toQ : ℝ) := by
  intro i
  have h : (L3508Cq i).toQ - (L3508Lo i).toQ ≤ (L3508Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3508Hwhi : ∀ i, ((L3508Hi i).toQ : ℝ) - ((L3508Cq i).toQ : ℝ) ≤ ((L3508Wq i).toQ : ℝ) := by
  intro i
  have h : (L3508Hi i).toQ - (L3508Cq i).toQ ≤ (L3508Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3508Ctx : NLCtx L3508Cert :=
  mkCtx L3508Cert L3508Hlo L3508Hhi L3508Hwlo L3508Hwhi

/-- **The packed terminal accepts `L3508`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3508Term : pCheckTerm L3508W L3508Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3508TermPos : ∀ x ∈ L3508Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3508Ctx) L3508W_le L3508W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3508Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3508Shape pshapes_len)
    L3508Shape hpos hfoldPS L3508Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3508Bank {x : Fin 6 → ℝ} (hx : x ∈ L3508Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3508TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3509 -/

def L3509Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3509Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3509Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3509Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3509Cert : NLICert6 := mkRad2Cert L3509Lo L3509Hi L3509Cq L3509Wq

def L3509W : Fin 6 → PInt := rad2W L3509Cert

theorem L3509W_le : ∀ i, (L3509Cert.wq i).toQ ≤ (L3509W i).toQ := rad2W_le _

theorem L3509W_nonneg : ∀ i, 0 ≤ (L3509Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3509Wq i).toQ := by fin_cases i <;> norm_num [L3509Wq, QR.toQ]
  exact h

theorem L3509Shape : L3509Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3509Hlo : ∀ i, ((L3509Lo i).toQ : ℝ) ≤ ((L3509Cq i).toQ : ℝ) := by
  intro i
  have h : (L3509Lo i).toQ ≤ (L3509Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3509Hhi : ∀ i, ((L3509Cq i).toQ : ℝ) ≤ ((L3509Hi i).toQ : ℝ) := by
  intro i
  have h : (L3509Cq i).toQ ≤ (L3509Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3509Hwlo : ∀ i, ((L3509Cq i).toQ : ℝ) - ((L3509Lo i).toQ : ℝ) ≤ ((L3509Wq i).toQ : ℝ) := by
  intro i
  have h : (L3509Cq i).toQ - (L3509Lo i).toQ ≤ (L3509Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3509Hwhi : ∀ i, ((L3509Hi i).toQ : ℝ) - ((L3509Cq i).toQ : ℝ) ≤ ((L3509Wq i).toQ : ℝ) := by
  intro i
  have h : (L3509Hi i).toQ - (L3509Cq i).toQ ≤ (L3509Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3509Ctx : NLCtx L3509Cert :=
  mkCtx L3509Cert L3509Hlo L3509Hhi L3509Hwlo L3509Hwhi

/-- **The packed terminal accepts `L3509`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3509Term : pCheckTerm L3509W L3509Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3509TermPos : ∀ x ∈ L3509Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3509Ctx) L3509W_le L3509W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3509Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3509Shape pshapes_len)
    L3509Shape hpos hfoldPS L3509Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3509Bank {x : Fin 6 → ℝ} (hx : x ∈ L3509Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3509TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3510 -/

def L3510Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3510Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3510Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3510Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3510Cert : NLICert6 := mkRad2Cert L3510Lo L3510Hi L3510Cq L3510Wq

def L3510W : Fin 6 → PInt := rad2W L3510Cert

theorem L3510W_le : ∀ i, (L3510Cert.wq i).toQ ≤ (L3510W i).toQ := rad2W_le _

theorem L3510W_nonneg : ∀ i, 0 ≤ (L3510Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3510Wq i).toQ := by fin_cases i <;> norm_num [L3510Wq, QR.toQ]
  exact h

theorem L3510Shape : L3510Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3510Hlo : ∀ i, ((L3510Lo i).toQ : ℝ) ≤ ((L3510Cq i).toQ : ℝ) := by
  intro i
  have h : (L3510Lo i).toQ ≤ (L3510Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3510Hhi : ∀ i, ((L3510Cq i).toQ : ℝ) ≤ ((L3510Hi i).toQ : ℝ) := by
  intro i
  have h : (L3510Cq i).toQ ≤ (L3510Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3510Hwlo : ∀ i, ((L3510Cq i).toQ : ℝ) - ((L3510Lo i).toQ : ℝ) ≤ ((L3510Wq i).toQ : ℝ) := by
  intro i
  have h : (L3510Cq i).toQ - (L3510Lo i).toQ ≤ (L3510Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3510Hwhi : ∀ i, ((L3510Hi i).toQ : ℝ) - ((L3510Cq i).toQ : ℝ) ≤ ((L3510Wq i).toQ : ℝ) := by
  intro i
  have h : (L3510Hi i).toQ - (L3510Cq i).toQ ≤ (L3510Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3510Ctx : NLCtx L3510Cert :=
  mkCtx L3510Cert L3510Hlo L3510Hhi L3510Hwlo L3510Hwhi

/-- **The packed terminal accepts `L3510`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3510Term : pCheckTerm L3510W L3510Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3510TermPos : ∀ x ∈ L3510Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3510Ctx) L3510W_le L3510W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3510Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3510Shape pshapes_len)
    L3510Shape hpos hfoldPS L3510Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3510Bank {x : Fin 6 → ℝ} (hx : x ∈ L3510Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3510TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3511 -/

def L3511Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3511Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3511Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3511Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3511Cert : NLICert6 := mkRad2Cert L3511Lo L3511Hi L3511Cq L3511Wq

def L3511W : Fin 6 → PInt := rad2W L3511Cert

theorem L3511W_le : ∀ i, (L3511Cert.wq i).toQ ≤ (L3511W i).toQ := rad2W_le _

theorem L3511W_nonneg : ∀ i, 0 ≤ (L3511Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3511Wq i).toQ := by fin_cases i <;> norm_num [L3511Wq, QR.toQ]
  exact h

theorem L3511Shape : L3511Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3511Hlo : ∀ i, ((L3511Lo i).toQ : ℝ) ≤ ((L3511Cq i).toQ : ℝ) := by
  intro i
  have h : (L3511Lo i).toQ ≤ (L3511Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3511Hhi : ∀ i, ((L3511Cq i).toQ : ℝ) ≤ ((L3511Hi i).toQ : ℝ) := by
  intro i
  have h : (L3511Cq i).toQ ≤ (L3511Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3511Hwlo : ∀ i, ((L3511Cq i).toQ : ℝ) - ((L3511Lo i).toQ : ℝ) ≤ ((L3511Wq i).toQ : ℝ) := by
  intro i
  have h : (L3511Cq i).toQ - (L3511Lo i).toQ ≤ (L3511Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3511Hwhi : ∀ i, ((L3511Hi i).toQ : ℝ) - ((L3511Cq i).toQ : ℝ) ≤ ((L3511Wq i).toQ : ℝ) := by
  intro i
  have h : (L3511Hi i).toQ - (L3511Cq i).toQ ≤ (L3511Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3511Ctx : NLCtx L3511Cert :=
  mkCtx L3511Cert L3511Hlo L3511Hhi L3511Hwlo L3511Hwhi

/-- **The packed terminal accepts `L3511`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3511Term : pCheckTerm L3511W L3511Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3511TermPos : ∀ x ∈ L3511Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3511Ctx) L3511W_le L3511W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3511Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3511Shape pshapes_len)
    L3511Shape hpos hfoldPS L3511Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3511Bank {x : Fin 6 → ℝ} (hx : x ∈ L3511Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3511TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3512 -/

def L3512Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3512Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3512Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3512Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3512Cert : NLICert6 := mkRad2Cert L3512Lo L3512Hi L3512Cq L3512Wq

def L3512W : Fin 6 → PInt := rad2W L3512Cert

theorem L3512W_le : ∀ i, (L3512Cert.wq i).toQ ≤ (L3512W i).toQ := rad2W_le _

theorem L3512W_nonneg : ∀ i, 0 ≤ (L3512Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3512Wq i).toQ := by fin_cases i <;> norm_num [L3512Wq, QR.toQ]
  exact h

theorem L3512Shape : L3512Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3512Hlo : ∀ i, ((L3512Lo i).toQ : ℝ) ≤ ((L3512Cq i).toQ : ℝ) := by
  intro i
  have h : (L3512Lo i).toQ ≤ (L3512Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3512Hhi : ∀ i, ((L3512Cq i).toQ : ℝ) ≤ ((L3512Hi i).toQ : ℝ) := by
  intro i
  have h : (L3512Cq i).toQ ≤ (L3512Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3512Hwlo : ∀ i, ((L3512Cq i).toQ : ℝ) - ((L3512Lo i).toQ : ℝ) ≤ ((L3512Wq i).toQ : ℝ) := by
  intro i
  have h : (L3512Cq i).toQ - (L3512Lo i).toQ ≤ (L3512Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3512Hwhi : ∀ i, ((L3512Hi i).toQ : ℝ) - ((L3512Cq i).toQ : ℝ) ≤ ((L3512Wq i).toQ : ℝ) := by
  intro i
  have h : (L3512Hi i).toQ - (L3512Cq i).toQ ≤ (L3512Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3512Ctx : NLCtx L3512Cert :=
  mkCtx L3512Cert L3512Hlo L3512Hhi L3512Hwlo L3512Hwhi

/-- **The packed terminal accepts `L3512`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3512Term : pCheckTerm L3512W L3512Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3512TermPos : ∀ x ∈ L3512Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3512Ctx) L3512W_le L3512W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3512Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3512Shape pshapes_len)
    L3512Shape hpos hfoldPS L3512Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3512Bank {x : Fin 6 → ℝ} (hx : x ∈ L3512Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3512TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3513 -/

def L3513Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3513Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3513Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3513Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3513Cert : NLICert6 := mkRad2Cert L3513Lo L3513Hi L3513Cq L3513Wq

def L3513W : Fin 6 → PInt := rad2W L3513Cert

theorem L3513W_le : ∀ i, (L3513Cert.wq i).toQ ≤ (L3513W i).toQ := rad2W_le _

theorem L3513W_nonneg : ∀ i, 0 ≤ (L3513Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3513Wq i).toQ := by fin_cases i <;> norm_num [L3513Wq, QR.toQ]
  exact h

theorem L3513Shape : L3513Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3513Hlo : ∀ i, ((L3513Lo i).toQ : ℝ) ≤ ((L3513Cq i).toQ : ℝ) := by
  intro i
  have h : (L3513Lo i).toQ ≤ (L3513Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3513Hhi : ∀ i, ((L3513Cq i).toQ : ℝ) ≤ ((L3513Hi i).toQ : ℝ) := by
  intro i
  have h : (L3513Cq i).toQ ≤ (L3513Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3513Hwlo : ∀ i, ((L3513Cq i).toQ : ℝ) - ((L3513Lo i).toQ : ℝ) ≤ ((L3513Wq i).toQ : ℝ) := by
  intro i
  have h : (L3513Cq i).toQ - (L3513Lo i).toQ ≤ (L3513Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3513Hwhi : ∀ i, ((L3513Hi i).toQ : ℝ) - ((L3513Cq i).toQ : ℝ) ≤ ((L3513Wq i).toQ : ℝ) := by
  intro i
  have h : (L3513Hi i).toQ - (L3513Cq i).toQ ≤ (L3513Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3513Ctx : NLCtx L3513Cert :=
  mkCtx L3513Cert L3513Hlo L3513Hhi L3513Hwlo L3513Hwhi

/-- **The packed terminal accepts `L3513`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3513Term : pCheckTerm L3513W L3513Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3513TermPos : ∀ x ∈ L3513Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3513Ctx) L3513W_le L3513W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3513Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3513Shape pshapes_len)
    L3513Shape hpos hfoldPS L3513Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3513Bank {x : Fin 6 → ℝ} (hx : x ∈ L3513Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3513TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3514 -/

def L3514Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3514Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3514Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3514Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3514Cert : NLICert6 := mkRad2Cert L3514Lo L3514Hi L3514Cq L3514Wq

def L3514W : Fin 6 → PInt := rad2W L3514Cert

theorem L3514W_le : ∀ i, (L3514Cert.wq i).toQ ≤ (L3514W i).toQ := rad2W_le _

theorem L3514W_nonneg : ∀ i, 0 ≤ (L3514Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3514Wq i).toQ := by fin_cases i <;> norm_num [L3514Wq, QR.toQ]
  exact h

theorem L3514Shape : L3514Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3514Hlo : ∀ i, ((L3514Lo i).toQ : ℝ) ≤ ((L3514Cq i).toQ : ℝ) := by
  intro i
  have h : (L3514Lo i).toQ ≤ (L3514Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3514Hhi : ∀ i, ((L3514Cq i).toQ : ℝ) ≤ ((L3514Hi i).toQ : ℝ) := by
  intro i
  have h : (L3514Cq i).toQ ≤ (L3514Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3514Hwlo : ∀ i, ((L3514Cq i).toQ : ℝ) - ((L3514Lo i).toQ : ℝ) ≤ ((L3514Wq i).toQ : ℝ) := by
  intro i
  have h : (L3514Cq i).toQ - (L3514Lo i).toQ ≤ (L3514Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3514Hwhi : ∀ i, ((L3514Hi i).toQ : ℝ) - ((L3514Cq i).toQ : ℝ) ≤ ((L3514Wq i).toQ : ℝ) := by
  intro i
  have h : (L3514Hi i).toQ - (L3514Cq i).toQ ≤ (L3514Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3514Ctx : NLCtx L3514Cert :=
  mkCtx L3514Cert L3514Hlo L3514Hhi L3514Hwlo L3514Hwhi

/-- **The packed terminal accepts `L3514`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3514Term : pCheckTerm L3514W L3514Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3514TermPos : ∀ x ∈ L3514Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3514Ctx) L3514W_le L3514W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3514Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3514Shape pshapes_len)
    L3514Shape hpos hfoldPS L3514Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3514Bank {x : Fin 6 → ℝ} (hx : x ∈ L3514Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3514TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3515 -/

def L3515Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3515Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3515Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3515Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3515Cert : NLICert6 := mkRad2Cert L3515Lo L3515Hi L3515Cq L3515Wq

def L3515W : Fin 6 → PInt := rad2W L3515Cert

theorem L3515W_le : ∀ i, (L3515Cert.wq i).toQ ≤ (L3515W i).toQ := rad2W_le _

theorem L3515W_nonneg : ∀ i, 0 ≤ (L3515Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3515Wq i).toQ := by fin_cases i <;> norm_num [L3515Wq, QR.toQ]
  exact h

theorem L3515Shape : L3515Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3515Hlo : ∀ i, ((L3515Lo i).toQ : ℝ) ≤ ((L3515Cq i).toQ : ℝ) := by
  intro i
  have h : (L3515Lo i).toQ ≤ (L3515Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3515Hhi : ∀ i, ((L3515Cq i).toQ : ℝ) ≤ ((L3515Hi i).toQ : ℝ) := by
  intro i
  have h : (L3515Cq i).toQ ≤ (L3515Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3515Hwlo : ∀ i, ((L3515Cq i).toQ : ℝ) - ((L3515Lo i).toQ : ℝ) ≤ ((L3515Wq i).toQ : ℝ) := by
  intro i
  have h : (L3515Cq i).toQ - (L3515Lo i).toQ ≤ (L3515Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3515Hwhi : ∀ i, ((L3515Hi i).toQ : ℝ) - ((L3515Cq i).toQ : ℝ) ≤ ((L3515Wq i).toQ : ℝ) := by
  intro i
  have h : (L3515Hi i).toQ - (L3515Cq i).toQ ≤ (L3515Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3515Ctx : NLCtx L3515Cert :=
  mkCtx L3515Cert L3515Hlo L3515Hhi L3515Hwlo L3515Hwhi

/-- **The packed terminal accepts `L3515`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3515Term : pCheckTerm L3515W L3515Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3515TermPos : ∀ x ∈ L3515Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3515Ctx) L3515W_le L3515W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3515Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3515Shape pshapes_len)
    L3515Shape hpos hfoldPS L3515Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3515Bank {x : Fin 6 → ℝ} (hx : x ∈ L3515Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3515TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3516 -/

def L3516Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3516Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3516Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3516Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3516Cert : NLICert6 := mkRad2Cert L3516Lo L3516Hi L3516Cq L3516Wq

def L3516W : Fin 6 → PInt := rad2W L3516Cert

theorem L3516W_le : ∀ i, (L3516Cert.wq i).toQ ≤ (L3516W i).toQ := rad2W_le _

theorem L3516W_nonneg : ∀ i, 0 ≤ (L3516Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3516Wq i).toQ := by fin_cases i <;> norm_num [L3516Wq, QR.toQ]
  exact h

theorem L3516Shape : L3516Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3516Hlo : ∀ i, ((L3516Lo i).toQ : ℝ) ≤ ((L3516Cq i).toQ : ℝ) := by
  intro i
  have h : (L3516Lo i).toQ ≤ (L3516Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3516Hhi : ∀ i, ((L3516Cq i).toQ : ℝ) ≤ ((L3516Hi i).toQ : ℝ) := by
  intro i
  have h : (L3516Cq i).toQ ≤ (L3516Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3516Hwlo : ∀ i, ((L3516Cq i).toQ : ℝ) - ((L3516Lo i).toQ : ℝ) ≤ ((L3516Wq i).toQ : ℝ) := by
  intro i
  have h : (L3516Cq i).toQ - (L3516Lo i).toQ ≤ (L3516Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3516Hwhi : ∀ i, ((L3516Hi i).toQ : ℝ) - ((L3516Cq i).toQ : ℝ) ≤ ((L3516Wq i).toQ : ℝ) := by
  intro i
  have h : (L3516Hi i).toQ - (L3516Cq i).toQ ≤ (L3516Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3516Ctx : NLCtx L3516Cert :=
  mkCtx L3516Cert L3516Hlo L3516Hhi L3516Hwlo L3516Hwhi

/-- **The packed terminal accepts `L3516`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3516Term : pCheckTerm L3516W L3516Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3516TermPos : ∀ x ∈ L3516Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3516Ctx) L3516W_le L3516W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3516Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3516Shape pshapes_len)
    L3516Shape hpos hfoldPS L3516Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3516Bank {x : Fin 6 → ℝ} (hx : x ∈ L3516Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3516TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3517 -/

def L3517Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3517Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def L3517Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L3517Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3517Cert : NLICert6 := mkRad2Cert L3517Lo L3517Hi L3517Cq L3517Wq

def L3517W : Fin 6 → PInt := rad2W L3517Cert

theorem L3517W_le : ∀ i, (L3517Cert.wq i).toQ ≤ (L3517W i).toQ := rad2W_le _

theorem L3517W_nonneg : ∀ i, 0 ≤ (L3517Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3517Wq i).toQ := by fin_cases i <;> norm_num [L3517Wq, QR.toQ]
  exact h

theorem L3517Shape : L3517Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3517Hlo : ∀ i, ((L3517Lo i).toQ : ℝ) ≤ ((L3517Cq i).toQ : ℝ) := by
  intro i
  have h : (L3517Lo i).toQ ≤ (L3517Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3517Hhi : ∀ i, ((L3517Cq i).toQ : ℝ) ≤ ((L3517Hi i).toQ : ℝ) := by
  intro i
  have h : (L3517Cq i).toQ ≤ (L3517Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3517Hwlo : ∀ i, ((L3517Cq i).toQ : ℝ) - ((L3517Lo i).toQ : ℝ) ≤ ((L3517Wq i).toQ : ℝ) := by
  intro i
  have h : (L3517Cq i).toQ - (L3517Lo i).toQ ≤ (L3517Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3517Hwhi : ∀ i, ((L3517Hi i).toQ : ℝ) - ((L3517Cq i).toQ : ℝ) ≤ ((L3517Wq i).toQ : ℝ) := by
  intro i
  have h : (L3517Hi i).toQ - (L3517Cq i).toQ ≤ (L3517Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3517Ctx : NLCtx L3517Cert :=
  mkCtx L3517Cert L3517Hlo L3517Hhi L3517Hwlo L3517Hwhi

/-- **The packed terminal accepts `L3517`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3517Term : pCheckTerm L3517W L3517Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3517TermPos : ∀ x ∈ L3517Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3517Ctx) L3517W_le L3517W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3517Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3517Shape pshapes_len)
    L3517Shape hpos hfoldPS L3517Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3517Bank {x : Fin 6 → ℝ} (hx : x ∈ L3517Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3517TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3518 -/

def L3518Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3518Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3518Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L3518Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3518Cert : NLICert6 := mkRad2Cert L3518Lo L3518Hi L3518Cq L3518Wq

def L3518W : Fin 6 → PInt := rad2W L3518Cert

theorem L3518W_le : ∀ i, (L3518Cert.wq i).toQ ≤ (L3518W i).toQ := rad2W_le _

theorem L3518W_nonneg : ∀ i, 0 ≤ (L3518Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3518Wq i).toQ := by fin_cases i <;> norm_num [L3518Wq, QR.toQ]
  exact h

theorem L3518Shape : L3518Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3518Hlo : ∀ i, ((L3518Lo i).toQ : ℝ) ≤ ((L3518Cq i).toQ : ℝ) := by
  intro i
  have h : (L3518Lo i).toQ ≤ (L3518Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3518Hhi : ∀ i, ((L3518Cq i).toQ : ℝ) ≤ ((L3518Hi i).toQ : ℝ) := by
  intro i
  have h : (L3518Cq i).toQ ≤ (L3518Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3518Hwlo : ∀ i, ((L3518Cq i).toQ : ℝ) - ((L3518Lo i).toQ : ℝ) ≤ ((L3518Wq i).toQ : ℝ) := by
  intro i
  have h : (L3518Cq i).toQ - (L3518Lo i).toQ ≤ (L3518Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3518Hwhi : ∀ i, ((L3518Hi i).toQ : ℝ) - ((L3518Cq i).toQ : ℝ) ≤ ((L3518Wq i).toQ : ℝ) := by
  intro i
  have h : (L3518Hi i).toQ - (L3518Cq i).toQ ≤ (L3518Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3518Ctx : NLCtx L3518Cert :=
  mkCtx L3518Cert L3518Hlo L3518Hhi L3518Hwlo L3518Hwhi

/-- **The packed terminal accepts `L3518`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3518Term : pCheckTerm L3518W L3518Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3518TermPos : ∀ x ∈ L3518Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3518Ctx) L3518W_le L3518W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3518Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3518Shape pshapes_len)
    L3518Shape hpos hfoldPS L3518Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3518Bank {x : Fin 6 → ℝ} (hx : x ∈ L3518Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3518TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3519 -/

def L3519Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3519Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(58691 : Int), 24999⟩]
def L3519Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L3519Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3519Cert : NLICert6 := mkRad2Cert L3519Lo L3519Hi L3519Cq L3519Wq

def L3519W : Fin 6 → PInt := rad2W L3519Cert

theorem L3519W_le : ∀ i, (L3519Cert.wq i).toQ ≤ (L3519W i).toQ := rad2W_le _

theorem L3519W_nonneg : ∀ i, 0 ≤ (L3519Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3519Wq i).toQ := by fin_cases i <;> norm_num [L3519Wq, QR.toQ]
  exact h

theorem L3519Shape : L3519Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3519Hlo : ∀ i, ((L3519Lo i).toQ : ℝ) ≤ ((L3519Cq i).toQ : ℝ) := by
  intro i
  have h : (L3519Lo i).toQ ≤ (L3519Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3519Hhi : ∀ i, ((L3519Cq i).toQ : ℝ) ≤ ((L3519Hi i).toQ : ℝ) := by
  intro i
  have h : (L3519Cq i).toQ ≤ (L3519Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3519Hwlo : ∀ i, ((L3519Cq i).toQ : ℝ) - ((L3519Lo i).toQ : ℝ) ≤ ((L3519Wq i).toQ : ℝ) := by
  intro i
  have h : (L3519Cq i).toQ - (L3519Lo i).toQ ≤ (L3519Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3519Hwhi : ∀ i, ((L3519Hi i).toQ : ℝ) - ((L3519Cq i).toQ : ℝ) ≤ ((L3519Wq i).toQ : ℝ) := by
  intro i
  have h : (L3519Hi i).toQ - (L3519Cq i).toQ ≤ (L3519Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3519Ctx : NLCtx L3519Cert :=
  mkCtx L3519Cert L3519Hlo L3519Hhi L3519Hwlo L3519Hwhi

/-- **The packed terminal accepts `L3519`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3519Term : pCheckTerm L3519W L3519Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3519TermPos : ∀ x ∈ L3519Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3519Ctx) L3519W_le L3519W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3519Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3519Shape pshapes_len)
    L3519Shape hpos hfoldPS L3519Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3519Bank {x : Fin 6 → ℝ} (hx : x ∈ L3519Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3519TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
