/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_094 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1504 -/

def L1504Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1504Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1504Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1504Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1504Cert : NLICert6 := mkRad2Cert L1504Lo L1504Hi L1504Cq L1504Wq

def L1504W : Fin 6 → PInt := rad2W L1504Cert

theorem L1504W_le : ∀ i, (L1504Cert.wq i).toQ ≤ (L1504W i).toQ := rad2W_le _

theorem L1504W_nonneg : ∀ i, 0 ≤ (L1504Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1504Wq i).toQ := by fin_cases i <;> norm_num [L1504Wq, QR.toQ]
  exact h

theorem L1504Shape : L1504Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1504Hlo : ∀ i, ((L1504Lo i).toQ : ℝ) ≤ ((L1504Cq i).toQ : ℝ) := by
  intro i
  have h : (L1504Lo i).toQ ≤ (L1504Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1504Hhi : ∀ i, ((L1504Cq i).toQ : ℝ) ≤ ((L1504Hi i).toQ : ℝ) := by
  intro i
  have h : (L1504Cq i).toQ ≤ (L1504Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1504Hwlo : ∀ i, ((L1504Cq i).toQ : ℝ) - ((L1504Lo i).toQ : ℝ) ≤ ((L1504Wq i).toQ : ℝ) := by
  intro i
  have h : (L1504Cq i).toQ - (L1504Lo i).toQ ≤ (L1504Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1504Hwhi : ∀ i, ((L1504Hi i).toQ : ℝ) - ((L1504Cq i).toQ : ℝ) ≤ ((L1504Wq i).toQ : ℝ) := by
  intro i
  have h : (L1504Hi i).toQ - (L1504Cq i).toQ ≤ (L1504Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1504Ctx : NLCtx L1504Cert :=
  mkCtx L1504Cert L1504Hlo L1504Hhi L1504Hwlo L1504Hwhi

/-- **The packed terminal accepts `L1504`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1504Term : pCheckTerm L1504W L1504Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1504TermPos : ∀ x ∈ L1504Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1504Ctx) L1504W_le L1504W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1504Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1504Shape pshapes_len)
    L1504Shape hpos hfoldPS L1504Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1504Bank {x : Fin 6 → ℝ} (hx : x ∈ L1504Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1504TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1505 -/

def L1505Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1505Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1505Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1505Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1505Cert : NLICert6 := mkRad2Cert L1505Lo L1505Hi L1505Cq L1505Wq

def L1505W : Fin 6 → PInt := rad2W L1505Cert

theorem L1505W_le : ∀ i, (L1505Cert.wq i).toQ ≤ (L1505W i).toQ := rad2W_le _

theorem L1505W_nonneg : ∀ i, 0 ≤ (L1505Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1505Wq i).toQ := by fin_cases i <;> norm_num [L1505Wq, QR.toQ]
  exact h

theorem L1505Shape : L1505Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1505Hlo : ∀ i, ((L1505Lo i).toQ : ℝ) ≤ ((L1505Cq i).toQ : ℝ) := by
  intro i
  have h : (L1505Lo i).toQ ≤ (L1505Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1505Hhi : ∀ i, ((L1505Cq i).toQ : ℝ) ≤ ((L1505Hi i).toQ : ℝ) := by
  intro i
  have h : (L1505Cq i).toQ ≤ (L1505Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1505Hwlo : ∀ i, ((L1505Cq i).toQ : ℝ) - ((L1505Lo i).toQ : ℝ) ≤ ((L1505Wq i).toQ : ℝ) := by
  intro i
  have h : (L1505Cq i).toQ - (L1505Lo i).toQ ≤ (L1505Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1505Hwhi : ∀ i, ((L1505Hi i).toQ : ℝ) - ((L1505Cq i).toQ : ℝ) ≤ ((L1505Wq i).toQ : ℝ) := by
  intro i
  have h : (L1505Hi i).toQ - (L1505Cq i).toQ ≤ (L1505Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1505Ctx : NLCtx L1505Cert :=
  mkCtx L1505Cert L1505Hlo L1505Hhi L1505Hwlo L1505Hwhi

/-- **The packed terminal accepts `L1505`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1505Term : pCheckTerm L1505W L1505Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1505TermPos : ∀ x ∈ L1505Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1505Ctx) L1505W_le L1505W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1505Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1505Shape pshapes_len)
    L1505Shape hpos hfoldPS L1505Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1505Bank {x : Fin 6 → ℝ} (hx : x ∈ L1505Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1505TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1506 -/

def L1506Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1506Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1506Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1506Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1506Cert : NLICert6 := mkRad2Cert L1506Lo L1506Hi L1506Cq L1506Wq

def L1506W : Fin 6 → PInt := rad2W L1506Cert

theorem L1506W_le : ∀ i, (L1506Cert.wq i).toQ ≤ (L1506W i).toQ := rad2W_le _

theorem L1506W_nonneg : ∀ i, 0 ≤ (L1506Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1506Wq i).toQ := by fin_cases i <;> norm_num [L1506Wq, QR.toQ]
  exact h

theorem L1506Shape : L1506Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1506Hlo : ∀ i, ((L1506Lo i).toQ : ℝ) ≤ ((L1506Cq i).toQ : ℝ) := by
  intro i
  have h : (L1506Lo i).toQ ≤ (L1506Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1506Hhi : ∀ i, ((L1506Cq i).toQ : ℝ) ≤ ((L1506Hi i).toQ : ℝ) := by
  intro i
  have h : (L1506Cq i).toQ ≤ (L1506Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1506Hwlo : ∀ i, ((L1506Cq i).toQ : ℝ) - ((L1506Lo i).toQ : ℝ) ≤ ((L1506Wq i).toQ : ℝ) := by
  intro i
  have h : (L1506Cq i).toQ - (L1506Lo i).toQ ≤ (L1506Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1506Hwhi : ∀ i, ((L1506Hi i).toQ : ℝ) - ((L1506Cq i).toQ : ℝ) ≤ ((L1506Wq i).toQ : ℝ) := by
  intro i
  have h : (L1506Hi i).toQ - (L1506Cq i).toQ ≤ (L1506Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1506Ctx : NLCtx L1506Cert :=
  mkCtx L1506Cert L1506Hlo L1506Hhi L1506Hwlo L1506Hwhi

/-- **The packed terminal accepts `L1506`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1506Term : pCheckTerm L1506W L1506Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1506TermPos : ∀ x ∈ L1506Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1506Ctx) L1506W_le L1506W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1506Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1506Shape pshapes_len)
    L1506Shape hpos hfoldPS L1506Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1506Bank {x : Fin 6 → ℝ} (hx : x ∈ L1506Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1506TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1507 -/

def L1507Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1507Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1507Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1507Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1507Cert : NLICert6 := mkRad2Cert L1507Lo L1507Hi L1507Cq L1507Wq

def L1507W : Fin 6 → PInt := rad2W L1507Cert

theorem L1507W_le : ∀ i, (L1507Cert.wq i).toQ ≤ (L1507W i).toQ := rad2W_le _

theorem L1507W_nonneg : ∀ i, 0 ≤ (L1507Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1507Wq i).toQ := by fin_cases i <;> norm_num [L1507Wq, QR.toQ]
  exact h

theorem L1507Shape : L1507Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1507Hlo : ∀ i, ((L1507Lo i).toQ : ℝ) ≤ ((L1507Cq i).toQ : ℝ) := by
  intro i
  have h : (L1507Lo i).toQ ≤ (L1507Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1507Hhi : ∀ i, ((L1507Cq i).toQ : ℝ) ≤ ((L1507Hi i).toQ : ℝ) := by
  intro i
  have h : (L1507Cq i).toQ ≤ (L1507Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1507Hwlo : ∀ i, ((L1507Cq i).toQ : ℝ) - ((L1507Lo i).toQ : ℝ) ≤ ((L1507Wq i).toQ : ℝ) := by
  intro i
  have h : (L1507Cq i).toQ - (L1507Lo i).toQ ≤ (L1507Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1507Hwhi : ∀ i, ((L1507Hi i).toQ : ℝ) - ((L1507Cq i).toQ : ℝ) ≤ ((L1507Wq i).toQ : ℝ) := by
  intro i
  have h : (L1507Hi i).toQ - (L1507Cq i).toQ ≤ (L1507Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1507Ctx : NLCtx L1507Cert :=
  mkCtx L1507Cert L1507Hlo L1507Hhi L1507Hwlo L1507Hwhi

/-- **The packed terminal accepts `L1507`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1507Term : pCheckTerm L1507W L1507Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1507TermPos : ∀ x ∈ L1507Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1507Ctx) L1507W_le L1507W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1507Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1507Shape pshapes_len)
    L1507Shape hpos hfoldPS L1507Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1507Bank {x : Fin 6 → ℝ} (hx : x ∈ L1507Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1507TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1508 -/

def L1508Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1508Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1508Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1508Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1508Cert : NLICert6 := mkRad2Cert L1508Lo L1508Hi L1508Cq L1508Wq

def L1508W : Fin 6 → PInt := rad2W L1508Cert

theorem L1508W_le : ∀ i, (L1508Cert.wq i).toQ ≤ (L1508W i).toQ := rad2W_le _

theorem L1508W_nonneg : ∀ i, 0 ≤ (L1508Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1508Wq i).toQ := by fin_cases i <;> norm_num [L1508Wq, QR.toQ]
  exact h

theorem L1508Shape : L1508Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1508Hlo : ∀ i, ((L1508Lo i).toQ : ℝ) ≤ ((L1508Cq i).toQ : ℝ) := by
  intro i
  have h : (L1508Lo i).toQ ≤ (L1508Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1508Hhi : ∀ i, ((L1508Cq i).toQ : ℝ) ≤ ((L1508Hi i).toQ : ℝ) := by
  intro i
  have h : (L1508Cq i).toQ ≤ (L1508Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1508Hwlo : ∀ i, ((L1508Cq i).toQ : ℝ) - ((L1508Lo i).toQ : ℝ) ≤ ((L1508Wq i).toQ : ℝ) := by
  intro i
  have h : (L1508Cq i).toQ - (L1508Lo i).toQ ≤ (L1508Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1508Hwhi : ∀ i, ((L1508Hi i).toQ : ℝ) - ((L1508Cq i).toQ : ℝ) ≤ ((L1508Wq i).toQ : ℝ) := by
  intro i
  have h : (L1508Hi i).toQ - (L1508Cq i).toQ ≤ (L1508Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1508Ctx : NLCtx L1508Cert :=
  mkCtx L1508Cert L1508Hlo L1508Hhi L1508Hwlo L1508Hwhi

/-- **The packed terminal accepts `L1508`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1508Term : pCheckTerm L1508W L1508Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1508TermPos : ∀ x ∈ L1508Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1508Ctx) L1508W_le L1508W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1508Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1508Shape pshapes_len)
    L1508Shape hpos hfoldPS L1508Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1508Bank {x : Fin 6 → ℝ} (hx : x ∈ L1508Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1508TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1509 -/

def L1509Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1509Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1509Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1509Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1509Cert : NLICert6 := mkRad2Cert L1509Lo L1509Hi L1509Cq L1509Wq

def L1509W : Fin 6 → PInt := rad2W L1509Cert

theorem L1509W_le : ∀ i, (L1509Cert.wq i).toQ ≤ (L1509W i).toQ := rad2W_le _

theorem L1509W_nonneg : ∀ i, 0 ≤ (L1509Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1509Wq i).toQ := by fin_cases i <;> norm_num [L1509Wq, QR.toQ]
  exact h

theorem L1509Shape : L1509Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1509Hlo : ∀ i, ((L1509Lo i).toQ : ℝ) ≤ ((L1509Cq i).toQ : ℝ) := by
  intro i
  have h : (L1509Lo i).toQ ≤ (L1509Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1509Hhi : ∀ i, ((L1509Cq i).toQ : ℝ) ≤ ((L1509Hi i).toQ : ℝ) := by
  intro i
  have h : (L1509Cq i).toQ ≤ (L1509Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1509Hwlo : ∀ i, ((L1509Cq i).toQ : ℝ) - ((L1509Lo i).toQ : ℝ) ≤ ((L1509Wq i).toQ : ℝ) := by
  intro i
  have h : (L1509Cq i).toQ - (L1509Lo i).toQ ≤ (L1509Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1509Hwhi : ∀ i, ((L1509Hi i).toQ : ℝ) - ((L1509Cq i).toQ : ℝ) ≤ ((L1509Wq i).toQ : ℝ) := by
  intro i
  have h : (L1509Hi i).toQ - (L1509Cq i).toQ ≤ (L1509Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1509Ctx : NLCtx L1509Cert :=
  mkCtx L1509Cert L1509Hlo L1509Hhi L1509Hwlo L1509Hwhi

/-- **The packed terminal accepts `L1509`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1509Term : pCheckTerm L1509W L1509Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1509TermPos : ∀ x ∈ L1509Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1509Ctx) L1509W_le L1509W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1509Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1509Shape pshapes_len)
    L1509Shape hpos hfoldPS L1509Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1509Bank {x : Fin 6 → ℝ} (hx : x ∈ L1509Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1509TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1510 -/

def L1510Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1510Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1510Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1510Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1510Cert : NLICert6 := mkRad2Cert L1510Lo L1510Hi L1510Cq L1510Wq

def L1510W : Fin 6 → PInt := rad2W L1510Cert

theorem L1510W_le : ∀ i, (L1510Cert.wq i).toQ ≤ (L1510W i).toQ := rad2W_le _

theorem L1510W_nonneg : ∀ i, 0 ≤ (L1510Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1510Wq i).toQ := by fin_cases i <;> norm_num [L1510Wq, QR.toQ]
  exact h

theorem L1510Shape : L1510Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1510Hlo : ∀ i, ((L1510Lo i).toQ : ℝ) ≤ ((L1510Cq i).toQ : ℝ) := by
  intro i
  have h : (L1510Lo i).toQ ≤ (L1510Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1510Hhi : ∀ i, ((L1510Cq i).toQ : ℝ) ≤ ((L1510Hi i).toQ : ℝ) := by
  intro i
  have h : (L1510Cq i).toQ ≤ (L1510Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1510Hwlo : ∀ i, ((L1510Cq i).toQ : ℝ) - ((L1510Lo i).toQ : ℝ) ≤ ((L1510Wq i).toQ : ℝ) := by
  intro i
  have h : (L1510Cq i).toQ - (L1510Lo i).toQ ≤ (L1510Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1510Hwhi : ∀ i, ((L1510Hi i).toQ : ℝ) - ((L1510Cq i).toQ : ℝ) ≤ ((L1510Wq i).toQ : ℝ) := by
  intro i
  have h : (L1510Hi i).toQ - (L1510Cq i).toQ ≤ (L1510Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1510Ctx : NLCtx L1510Cert :=
  mkCtx L1510Cert L1510Hlo L1510Hhi L1510Hwlo L1510Hwhi

/-- **The packed terminal accepts `L1510`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1510Term : pCheckTerm L1510W L1510Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1510TermPos : ∀ x ∈ L1510Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1510Ctx) L1510W_le L1510W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1510Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1510Shape pshapes_len)
    L1510Shape hpos hfoldPS L1510Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1510Bank {x : Fin 6 → ℝ} (hx : x ∈ L1510Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1510TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1511 -/

def L1511Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1511Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1511Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1511Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1511Cert : NLICert6 := mkRad2Cert L1511Lo L1511Hi L1511Cq L1511Wq

def L1511W : Fin 6 → PInt := rad2W L1511Cert

theorem L1511W_le : ∀ i, (L1511Cert.wq i).toQ ≤ (L1511W i).toQ := rad2W_le _

theorem L1511W_nonneg : ∀ i, 0 ≤ (L1511Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1511Wq i).toQ := by fin_cases i <;> norm_num [L1511Wq, QR.toQ]
  exact h

theorem L1511Shape : L1511Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1511Hlo : ∀ i, ((L1511Lo i).toQ : ℝ) ≤ ((L1511Cq i).toQ : ℝ) := by
  intro i
  have h : (L1511Lo i).toQ ≤ (L1511Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1511Hhi : ∀ i, ((L1511Cq i).toQ : ℝ) ≤ ((L1511Hi i).toQ : ℝ) := by
  intro i
  have h : (L1511Cq i).toQ ≤ (L1511Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1511Hwlo : ∀ i, ((L1511Cq i).toQ : ℝ) - ((L1511Lo i).toQ : ℝ) ≤ ((L1511Wq i).toQ : ℝ) := by
  intro i
  have h : (L1511Cq i).toQ - (L1511Lo i).toQ ≤ (L1511Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1511Hwhi : ∀ i, ((L1511Hi i).toQ : ℝ) - ((L1511Cq i).toQ : ℝ) ≤ ((L1511Wq i).toQ : ℝ) := by
  intro i
  have h : (L1511Hi i).toQ - (L1511Cq i).toQ ≤ (L1511Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1511Ctx : NLCtx L1511Cert :=
  mkCtx L1511Cert L1511Hlo L1511Hhi L1511Hwlo L1511Hwhi

/-- **The packed terminal accepts `L1511`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1511Term : pCheckTerm L1511W L1511Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1511TermPos : ∀ x ∈ L1511Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1511Ctx) L1511W_le L1511W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1511Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1511Shape pshapes_len)
    L1511Shape hpos hfoldPS L1511Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1511Bank {x : Fin 6 → ℝ} (hx : x ∈ L1511Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1511TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1512 -/

def L1512Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1512Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1512Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1512Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1512Cert : NLICert6 := mkRad2Cert L1512Lo L1512Hi L1512Cq L1512Wq

def L1512W : Fin 6 → PInt := rad2W L1512Cert

theorem L1512W_le : ∀ i, (L1512Cert.wq i).toQ ≤ (L1512W i).toQ := rad2W_le _

theorem L1512W_nonneg : ∀ i, 0 ≤ (L1512Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1512Wq i).toQ := by fin_cases i <;> norm_num [L1512Wq, QR.toQ]
  exact h

theorem L1512Shape : L1512Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1512Hlo : ∀ i, ((L1512Lo i).toQ : ℝ) ≤ ((L1512Cq i).toQ : ℝ) := by
  intro i
  have h : (L1512Lo i).toQ ≤ (L1512Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1512Hhi : ∀ i, ((L1512Cq i).toQ : ℝ) ≤ ((L1512Hi i).toQ : ℝ) := by
  intro i
  have h : (L1512Cq i).toQ ≤ (L1512Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1512Hwlo : ∀ i, ((L1512Cq i).toQ : ℝ) - ((L1512Lo i).toQ : ℝ) ≤ ((L1512Wq i).toQ : ℝ) := by
  intro i
  have h : (L1512Cq i).toQ - (L1512Lo i).toQ ≤ (L1512Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1512Hwhi : ∀ i, ((L1512Hi i).toQ : ℝ) - ((L1512Cq i).toQ : ℝ) ≤ ((L1512Wq i).toQ : ℝ) := by
  intro i
  have h : (L1512Hi i).toQ - (L1512Cq i).toQ ≤ (L1512Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1512Ctx : NLCtx L1512Cert :=
  mkCtx L1512Cert L1512Hlo L1512Hhi L1512Hwlo L1512Hwhi

/-- **The packed terminal accepts `L1512`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1512Term : pCheckTerm L1512W L1512Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1512TermPos : ∀ x ∈ L1512Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1512Ctx) L1512W_le L1512W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1512Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1512Shape pshapes_len)
    L1512Shape hpos hfoldPS L1512Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1512Bank {x : Fin 6 → ℝ} (hx : x ∈ L1512Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1512TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1513 -/

def L1513Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1513Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1513Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1513Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1513Cert : NLICert6 := mkRad2Cert L1513Lo L1513Hi L1513Cq L1513Wq

def L1513W : Fin 6 → PInt := rad2W L1513Cert

theorem L1513W_le : ∀ i, (L1513Cert.wq i).toQ ≤ (L1513W i).toQ := rad2W_le _

theorem L1513W_nonneg : ∀ i, 0 ≤ (L1513Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1513Wq i).toQ := by fin_cases i <;> norm_num [L1513Wq, QR.toQ]
  exact h

theorem L1513Shape : L1513Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1513Hlo : ∀ i, ((L1513Lo i).toQ : ℝ) ≤ ((L1513Cq i).toQ : ℝ) := by
  intro i
  have h : (L1513Lo i).toQ ≤ (L1513Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1513Hhi : ∀ i, ((L1513Cq i).toQ : ℝ) ≤ ((L1513Hi i).toQ : ℝ) := by
  intro i
  have h : (L1513Cq i).toQ ≤ (L1513Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1513Hwlo : ∀ i, ((L1513Cq i).toQ : ℝ) - ((L1513Lo i).toQ : ℝ) ≤ ((L1513Wq i).toQ : ℝ) := by
  intro i
  have h : (L1513Cq i).toQ - (L1513Lo i).toQ ≤ (L1513Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1513Hwhi : ∀ i, ((L1513Hi i).toQ : ℝ) - ((L1513Cq i).toQ : ℝ) ≤ ((L1513Wq i).toQ : ℝ) := by
  intro i
  have h : (L1513Hi i).toQ - (L1513Cq i).toQ ≤ (L1513Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1513Ctx : NLCtx L1513Cert :=
  mkCtx L1513Cert L1513Hlo L1513Hhi L1513Hwlo L1513Hwhi

/-- **The packed terminal accepts `L1513`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1513Term : pCheckTerm L1513W L1513Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1513TermPos : ∀ x ∈ L1513Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1513Ctx) L1513W_le L1513W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1513Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1513Shape pshapes_len)
    L1513Shape hpos hfoldPS L1513Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1513Bank {x : Fin 6 → ℝ} (hx : x ∈ L1513Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1513TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1514 -/

def L1514Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1514Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1514Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1514Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1514Cert : NLICert6 := mkRad2Cert L1514Lo L1514Hi L1514Cq L1514Wq

def L1514W : Fin 6 → PInt := rad2W L1514Cert

theorem L1514W_le : ∀ i, (L1514Cert.wq i).toQ ≤ (L1514W i).toQ := rad2W_le _

theorem L1514W_nonneg : ∀ i, 0 ≤ (L1514Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1514Wq i).toQ := by fin_cases i <;> norm_num [L1514Wq, QR.toQ]
  exact h

theorem L1514Shape : L1514Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1514Hlo : ∀ i, ((L1514Lo i).toQ : ℝ) ≤ ((L1514Cq i).toQ : ℝ) := by
  intro i
  have h : (L1514Lo i).toQ ≤ (L1514Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1514Hhi : ∀ i, ((L1514Cq i).toQ : ℝ) ≤ ((L1514Hi i).toQ : ℝ) := by
  intro i
  have h : (L1514Cq i).toQ ≤ (L1514Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1514Hwlo : ∀ i, ((L1514Cq i).toQ : ℝ) - ((L1514Lo i).toQ : ℝ) ≤ ((L1514Wq i).toQ : ℝ) := by
  intro i
  have h : (L1514Cq i).toQ - (L1514Lo i).toQ ≤ (L1514Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1514Hwhi : ∀ i, ((L1514Hi i).toQ : ℝ) - ((L1514Cq i).toQ : ℝ) ≤ ((L1514Wq i).toQ : ℝ) := by
  intro i
  have h : (L1514Hi i).toQ - (L1514Cq i).toQ ≤ (L1514Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1514Ctx : NLCtx L1514Cert :=
  mkCtx L1514Cert L1514Hlo L1514Hhi L1514Hwlo L1514Hwhi

/-- **The packed terminal accepts `L1514`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1514Term : pCheckTerm L1514W L1514Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1514TermPos : ∀ x ∈ L1514Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1514Ctx) L1514W_le L1514W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1514Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1514Shape pshapes_len)
    L1514Shape hpos hfoldPS L1514Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1514Bank {x : Fin 6 → ℝ} (hx : x ∈ L1514Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1514TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1515 -/

def L1515Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1515Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1515Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1515Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1515Cert : NLICert6 := mkRad2Cert L1515Lo L1515Hi L1515Cq L1515Wq

def L1515W : Fin 6 → PInt := rad2W L1515Cert

theorem L1515W_le : ∀ i, (L1515Cert.wq i).toQ ≤ (L1515W i).toQ := rad2W_le _

theorem L1515W_nonneg : ∀ i, 0 ≤ (L1515Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1515Wq i).toQ := by fin_cases i <;> norm_num [L1515Wq, QR.toQ]
  exact h

theorem L1515Shape : L1515Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1515Hlo : ∀ i, ((L1515Lo i).toQ : ℝ) ≤ ((L1515Cq i).toQ : ℝ) := by
  intro i
  have h : (L1515Lo i).toQ ≤ (L1515Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1515Hhi : ∀ i, ((L1515Cq i).toQ : ℝ) ≤ ((L1515Hi i).toQ : ℝ) := by
  intro i
  have h : (L1515Cq i).toQ ≤ (L1515Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1515Hwlo : ∀ i, ((L1515Cq i).toQ : ℝ) - ((L1515Lo i).toQ : ℝ) ≤ ((L1515Wq i).toQ : ℝ) := by
  intro i
  have h : (L1515Cq i).toQ - (L1515Lo i).toQ ≤ (L1515Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1515Hwhi : ∀ i, ((L1515Hi i).toQ : ℝ) - ((L1515Cq i).toQ : ℝ) ≤ ((L1515Wq i).toQ : ℝ) := by
  intro i
  have h : (L1515Hi i).toQ - (L1515Cq i).toQ ≤ (L1515Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1515Ctx : NLCtx L1515Cert :=
  mkCtx L1515Cert L1515Hlo L1515Hhi L1515Hwlo L1515Hwhi

/-- **The packed terminal accepts `L1515`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1515Term : pCheckTerm L1515W L1515Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1515TermPos : ∀ x ∈ L1515Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1515Ctx) L1515W_le L1515W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1515Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1515Shape pshapes_len)
    L1515Shape hpos hfoldPS L1515Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1515Bank {x : Fin 6 → ℝ} (hx : x ∈ L1515Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1515TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1516 -/

def L1516Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1516Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1516Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1516Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1516Cert : NLICert6 := mkRad2Cert L1516Lo L1516Hi L1516Cq L1516Wq

def L1516W : Fin 6 → PInt := rad2W L1516Cert

theorem L1516W_le : ∀ i, (L1516Cert.wq i).toQ ≤ (L1516W i).toQ := rad2W_le _

theorem L1516W_nonneg : ∀ i, 0 ≤ (L1516Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1516Wq i).toQ := by fin_cases i <;> norm_num [L1516Wq, QR.toQ]
  exact h

theorem L1516Shape : L1516Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1516Hlo : ∀ i, ((L1516Lo i).toQ : ℝ) ≤ ((L1516Cq i).toQ : ℝ) := by
  intro i
  have h : (L1516Lo i).toQ ≤ (L1516Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1516Hhi : ∀ i, ((L1516Cq i).toQ : ℝ) ≤ ((L1516Hi i).toQ : ℝ) := by
  intro i
  have h : (L1516Cq i).toQ ≤ (L1516Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1516Hwlo : ∀ i, ((L1516Cq i).toQ : ℝ) - ((L1516Lo i).toQ : ℝ) ≤ ((L1516Wq i).toQ : ℝ) := by
  intro i
  have h : (L1516Cq i).toQ - (L1516Lo i).toQ ≤ (L1516Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1516Hwhi : ∀ i, ((L1516Hi i).toQ : ℝ) - ((L1516Cq i).toQ : ℝ) ≤ ((L1516Wq i).toQ : ℝ) := by
  intro i
  have h : (L1516Hi i).toQ - (L1516Cq i).toQ ≤ (L1516Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1516Ctx : NLCtx L1516Cert :=
  mkCtx L1516Cert L1516Hlo L1516Hhi L1516Hwlo L1516Hwhi

/-- **The packed terminal accepts `L1516`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1516Term : pCheckTerm L1516W L1516Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1516TermPos : ∀ x ∈ L1516Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1516Ctx) L1516W_le L1516W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1516Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1516Shape pshapes_len)
    L1516Shape hpos hfoldPS L1516Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1516Bank {x : Fin 6 → ℝ} (hx : x ∈ L1516Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1516TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1517 -/

def L1517Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1517Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1517Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1517Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1517Cert : NLICert6 := mkRad2Cert L1517Lo L1517Hi L1517Cq L1517Wq

def L1517W : Fin 6 → PInt := rad2W L1517Cert

theorem L1517W_le : ∀ i, (L1517Cert.wq i).toQ ≤ (L1517W i).toQ := rad2W_le _

theorem L1517W_nonneg : ∀ i, 0 ≤ (L1517Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1517Wq i).toQ := by fin_cases i <;> norm_num [L1517Wq, QR.toQ]
  exact h

theorem L1517Shape : L1517Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1517Hlo : ∀ i, ((L1517Lo i).toQ : ℝ) ≤ ((L1517Cq i).toQ : ℝ) := by
  intro i
  have h : (L1517Lo i).toQ ≤ (L1517Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1517Hhi : ∀ i, ((L1517Cq i).toQ : ℝ) ≤ ((L1517Hi i).toQ : ℝ) := by
  intro i
  have h : (L1517Cq i).toQ ≤ (L1517Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1517Hwlo : ∀ i, ((L1517Cq i).toQ : ℝ) - ((L1517Lo i).toQ : ℝ) ≤ ((L1517Wq i).toQ : ℝ) := by
  intro i
  have h : (L1517Cq i).toQ - (L1517Lo i).toQ ≤ (L1517Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1517Hwhi : ∀ i, ((L1517Hi i).toQ : ℝ) - ((L1517Cq i).toQ : ℝ) ≤ ((L1517Wq i).toQ : ℝ) := by
  intro i
  have h : (L1517Hi i).toQ - (L1517Cq i).toQ ≤ (L1517Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1517Ctx : NLCtx L1517Cert :=
  mkCtx L1517Cert L1517Hlo L1517Hhi L1517Hwlo L1517Hwhi

/-- **The packed terminal accepts `L1517`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1517Term : pCheckTerm L1517W L1517Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1517TermPos : ∀ x ∈ L1517Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1517Ctx) L1517W_le L1517W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1517Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1517Shape pshapes_len)
    L1517Shape hpos hfoldPS L1517Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1517Bank {x : Fin 6 → ℝ} (hx : x ∈ L1517Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1517TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1518 -/

def L1518Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1518Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1518Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1518Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1518Cert : NLICert6 := mkRad2Cert L1518Lo L1518Hi L1518Cq L1518Wq

def L1518W : Fin 6 → PInt := rad2W L1518Cert

theorem L1518W_le : ∀ i, (L1518Cert.wq i).toQ ≤ (L1518W i).toQ := rad2W_le _

theorem L1518W_nonneg : ∀ i, 0 ≤ (L1518Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1518Wq i).toQ := by fin_cases i <;> norm_num [L1518Wq, QR.toQ]
  exact h

theorem L1518Shape : L1518Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1518Hlo : ∀ i, ((L1518Lo i).toQ : ℝ) ≤ ((L1518Cq i).toQ : ℝ) := by
  intro i
  have h : (L1518Lo i).toQ ≤ (L1518Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1518Hhi : ∀ i, ((L1518Cq i).toQ : ℝ) ≤ ((L1518Hi i).toQ : ℝ) := by
  intro i
  have h : (L1518Cq i).toQ ≤ (L1518Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1518Hwlo : ∀ i, ((L1518Cq i).toQ : ℝ) - ((L1518Lo i).toQ : ℝ) ≤ ((L1518Wq i).toQ : ℝ) := by
  intro i
  have h : (L1518Cq i).toQ - (L1518Lo i).toQ ≤ (L1518Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1518Hwhi : ∀ i, ((L1518Hi i).toQ : ℝ) - ((L1518Cq i).toQ : ℝ) ≤ ((L1518Wq i).toQ : ℝ) := by
  intro i
  have h : (L1518Hi i).toQ - (L1518Cq i).toQ ≤ (L1518Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1518Ctx : NLCtx L1518Cert :=
  mkCtx L1518Cert L1518Hlo L1518Hhi L1518Hwlo L1518Hwhi

/-- **The packed terminal accepts `L1518`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1518Term : pCheckTerm L1518W L1518Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1518TermPos : ∀ x ∈ L1518Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1518Ctx) L1518W_le L1518W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1518Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1518Shape pshapes_len)
    L1518Shape hpos hfoldPS L1518Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1518Bank {x : Fin 6 → ℝ} (hx : x ∈ L1518Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1518TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1519 -/

def L1519Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1519Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1519Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1519Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1519Cert : NLICert6 := mkRad2Cert L1519Lo L1519Hi L1519Cq L1519Wq

def L1519W : Fin 6 → PInt := rad2W L1519Cert

theorem L1519W_le : ∀ i, (L1519Cert.wq i).toQ ≤ (L1519W i).toQ := rad2W_le _

theorem L1519W_nonneg : ∀ i, 0 ≤ (L1519Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1519Wq i).toQ := by fin_cases i <;> norm_num [L1519Wq, QR.toQ]
  exact h

theorem L1519Shape : L1519Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1519Hlo : ∀ i, ((L1519Lo i).toQ : ℝ) ≤ ((L1519Cq i).toQ : ℝ) := by
  intro i
  have h : (L1519Lo i).toQ ≤ (L1519Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1519Hhi : ∀ i, ((L1519Cq i).toQ : ℝ) ≤ ((L1519Hi i).toQ : ℝ) := by
  intro i
  have h : (L1519Cq i).toQ ≤ (L1519Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1519Hwlo : ∀ i, ((L1519Cq i).toQ : ℝ) - ((L1519Lo i).toQ : ℝ) ≤ ((L1519Wq i).toQ : ℝ) := by
  intro i
  have h : (L1519Cq i).toQ - (L1519Lo i).toQ ≤ (L1519Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1519Hwhi : ∀ i, ((L1519Hi i).toQ : ℝ) - ((L1519Cq i).toQ : ℝ) ≤ ((L1519Wq i).toQ : ℝ) := by
  intro i
  have h : (L1519Hi i).toQ - (L1519Cq i).toQ ≤ (L1519Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1519Ctx : NLCtx L1519Cert :=
  mkCtx L1519Cert L1519Hlo L1519Hhi L1519Hwlo L1519Hwhi

/-- **The packed terminal accepts `L1519`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1519Term : pCheckTerm L1519W L1519Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1519TermPos : ∀ x ∈ L1519Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1519Ctx) L1519W_le L1519W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1519Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1519Shape pshapes_len)
    L1519Shape hpos hfoldPS L1519Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1519Bank {x : Fin 6 → ℝ} (hx : x ∈ L1519Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1519TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
