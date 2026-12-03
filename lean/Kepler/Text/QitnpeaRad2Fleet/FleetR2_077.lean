/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_077 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1232 -/

def L1232Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1232Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1232Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1232Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1232Cert : NLICert6 := mkRad2Cert L1232Lo L1232Hi L1232Cq L1232Wq

def L1232W : Fin 6 → PInt := rad2W L1232Cert

theorem L1232W_le : ∀ i, (L1232Cert.wq i).toQ ≤ (L1232W i).toQ := rad2W_le _

theorem L1232W_nonneg : ∀ i, 0 ≤ (L1232Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1232Wq i).toQ := by fin_cases i <;> norm_num [L1232Wq, QR.toQ]
  exact h

theorem L1232Shape : L1232Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1232Hlo : ∀ i, ((L1232Lo i).toQ : ℝ) ≤ ((L1232Cq i).toQ : ℝ) := by
  intro i
  have h : (L1232Lo i).toQ ≤ (L1232Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1232Hhi : ∀ i, ((L1232Cq i).toQ : ℝ) ≤ ((L1232Hi i).toQ : ℝ) := by
  intro i
  have h : (L1232Cq i).toQ ≤ (L1232Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1232Hwlo : ∀ i, ((L1232Cq i).toQ : ℝ) - ((L1232Lo i).toQ : ℝ) ≤ ((L1232Wq i).toQ : ℝ) := by
  intro i
  have h : (L1232Cq i).toQ - (L1232Lo i).toQ ≤ (L1232Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1232Hwhi : ∀ i, ((L1232Hi i).toQ : ℝ) - ((L1232Cq i).toQ : ℝ) ≤ ((L1232Wq i).toQ : ℝ) := by
  intro i
  have h : (L1232Hi i).toQ - (L1232Cq i).toQ ≤ (L1232Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1232Ctx : NLCtx L1232Cert :=
  mkCtx L1232Cert L1232Hlo L1232Hhi L1232Hwlo L1232Hwhi

/-- **The packed terminal accepts `L1232`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1232Term : pCheckTerm L1232W L1232Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1232TermPos : ∀ x ∈ L1232Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1232Ctx) L1232W_le L1232W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1232Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1232Shape pshapes_len)
    L1232Shape hpos hfoldPS L1232Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1232Bank {x : Fin 6 → ℝ} (hx : x ∈ L1232Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1232TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1233 -/

def L1233Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1233Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1233Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1233Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1233Cert : NLICert6 := mkRad2Cert L1233Lo L1233Hi L1233Cq L1233Wq

def L1233W : Fin 6 → PInt := rad2W L1233Cert

theorem L1233W_le : ∀ i, (L1233Cert.wq i).toQ ≤ (L1233W i).toQ := rad2W_le _

theorem L1233W_nonneg : ∀ i, 0 ≤ (L1233Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1233Wq i).toQ := by fin_cases i <;> norm_num [L1233Wq, QR.toQ]
  exact h

theorem L1233Shape : L1233Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1233Hlo : ∀ i, ((L1233Lo i).toQ : ℝ) ≤ ((L1233Cq i).toQ : ℝ) := by
  intro i
  have h : (L1233Lo i).toQ ≤ (L1233Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1233Hhi : ∀ i, ((L1233Cq i).toQ : ℝ) ≤ ((L1233Hi i).toQ : ℝ) := by
  intro i
  have h : (L1233Cq i).toQ ≤ (L1233Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1233Hwlo : ∀ i, ((L1233Cq i).toQ : ℝ) - ((L1233Lo i).toQ : ℝ) ≤ ((L1233Wq i).toQ : ℝ) := by
  intro i
  have h : (L1233Cq i).toQ - (L1233Lo i).toQ ≤ (L1233Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1233Hwhi : ∀ i, ((L1233Hi i).toQ : ℝ) - ((L1233Cq i).toQ : ℝ) ≤ ((L1233Wq i).toQ : ℝ) := by
  intro i
  have h : (L1233Hi i).toQ - (L1233Cq i).toQ ≤ (L1233Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1233Ctx : NLCtx L1233Cert :=
  mkCtx L1233Cert L1233Hlo L1233Hhi L1233Hwlo L1233Hwhi

/-- **The packed terminal accepts `L1233`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1233Term : pCheckTerm L1233W L1233Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1233TermPos : ∀ x ∈ L1233Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1233Ctx) L1233W_le L1233W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1233Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1233Shape pshapes_len)
    L1233Shape hpos hfoldPS L1233Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1233Bank {x : Fin 6 → ℝ} (hx : x ∈ L1233Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1233TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1234 -/

def L1234Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1234Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1234Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1234Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1234Cert : NLICert6 := mkRad2Cert L1234Lo L1234Hi L1234Cq L1234Wq

def L1234W : Fin 6 → PInt := rad2W L1234Cert

theorem L1234W_le : ∀ i, (L1234Cert.wq i).toQ ≤ (L1234W i).toQ := rad2W_le _

theorem L1234W_nonneg : ∀ i, 0 ≤ (L1234Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1234Wq i).toQ := by fin_cases i <;> norm_num [L1234Wq, QR.toQ]
  exact h

theorem L1234Shape : L1234Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1234Hlo : ∀ i, ((L1234Lo i).toQ : ℝ) ≤ ((L1234Cq i).toQ : ℝ) := by
  intro i
  have h : (L1234Lo i).toQ ≤ (L1234Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1234Hhi : ∀ i, ((L1234Cq i).toQ : ℝ) ≤ ((L1234Hi i).toQ : ℝ) := by
  intro i
  have h : (L1234Cq i).toQ ≤ (L1234Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1234Hwlo : ∀ i, ((L1234Cq i).toQ : ℝ) - ((L1234Lo i).toQ : ℝ) ≤ ((L1234Wq i).toQ : ℝ) := by
  intro i
  have h : (L1234Cq i).toQ - (L1234Lo i).toQ ≤ (L1234Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1234Hwhi : ∀ i, ((L1234Hi i).toQ : ℝ) - ((L1234Cq i).toQ : ℝ) ≤ ((L1234Wq i).toQ : ℝ) := by
  intro i
  have h : (L1234Hi i).toQ - (L1234Cq i).toQ ≤ (L1234Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1234Ctx : NLCtx L1234Cert :=
  mkCtx L1234Cert L1234Hlo L1234Hhi L1234Hwlo L1234Hwhi

/-- **The packed terminal accepts `L1234`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1234Term : pCheckTerm L1234W L1234Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1234TermPos : ∀ x ∈ L1234Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1234Ctx) L1234W_le L1234W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1234Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1234Shape pshapes_len)
    L1234Shape hpos hfoldPS L1234Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1234Bank {x : Fin 6 → ℝ} (hx : x ∈ L1234Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1234TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1235 -/

def L1235Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1235Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1235Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1235Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1235Cert : NLICert6 := mkRad2Cert L1235Lo L1235Hi L1235Cq L1235Wq

def L1235W : Fin 6 → PInt := rad2W L1235Cert

theorem L1235W_le : ∀ i, (L1235Cert.wq i).toQ ≤ (L1235W i).toQ := rad2W_le _

theorem L1235W_nonneg : ∀ i, 0 ≤ (L1235Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1235Wq i).toQ := by fin_cases i <;> norm_num [L1235Wq, QR.toQ]
  exact h

theorem L1235Shape : L1235Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1235Hlo : ∀ i, ((L1235Lo i).toQ : ℝ) ≤ ((L1235Cq i).toQ : ℝ) := by
  intro i
  have h : (L1235Lo i).toQ ≤ (L1235Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1235Hhi : ∀ i, ((L1235Cq i).toQ : ℝ) ≤ ((L1235Hi i).toQ : ℝ) := by
  intro i
  have h : (L1235Cq i).toQ ≤ (L1235Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1235Hwlo : ∀ i, ((L1235Cq i).toQ : ℝ) - ((L1235Lo i).toQ : ℝ) ≤ ((L1235Wq i).toQ : ℝ) := by
  intro i
  have h : (L1235Cq i).toQ - (L1235Lo i).toQ ≤ (L1235Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1235Hwhi : ∀ i, ((L1235Hi i).toQ : ℝ) - ((L1235Cq i).toQ : ℝ) ≤ ((L1235Wq i).toQ : ℝ) := by
  intro i
  have h : (L1235Hi i).toQ - (L1235Cq i).toQ ≤ (L1235Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1235Ctx : NLCtx L1235Cert :=
  mkCtx L1235Cert L1235Hlo L1235Hhi L1235Hwlo L1235Hwhi

/-- **The packed terminal accepts `L1235`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1235Term : pCheckTerm L1235W L1235Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1235TermPos : ∀ x ∈ L1235Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1235Ctx) L1235W_le L1235W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1235Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1235Shape pshapes_len)
    L1235Shape hpos hfoldPS L1235Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1235Bank {x : Fin 6 → ℝ} (hx : x ∈ L1235Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1235TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1236 -/

def L1236Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1236Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1236Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1236Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1236Cert : NLICert6 := mkRad2Cert L1236Lo L1236Hi L1236Cq L1236Wq

def L1236W : Fin 6 → PInt := rad2W L1236Cert

theorem L1236W_le : ∀ i, (L1236Cert.wq i).toQ ≤ (L1236W i).toQ := rad2W_le _

theorem L1236W_nonneg : ∀ i, 0 ≤ (L1236Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1236Wq i).toQ := by fin_cases i <;> norm_num [L1236Wq, QR.toQ]
  exact h

theorem L1236Shape : L1236Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1236Hlo : ∀ i, ((L1236Lo i).toQ : ℝ) ≤ ((L1236Cq i).toQ : ℝ) := by
  intro i
  have h : (L1236Lo i).toQ ≤ (L1236Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1236Hhi : ∀ i, ((L1236Cq i).toQ : ℝ) ≤ ((L1236Hi i).toQ : ℝ) := by
  intro i
  have h : (L1236Cq i).toQ ≤ (L1236Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1236Hwlo : ∀ i, ((L1236Cq i).toQ : ℝ) - ((L1236Lo i).toQ : ℝ) ≤ ((L1236Wq i).toQ : ℝ) := by
  intro i
  have h : (L1236Cq i).toQ - (L1236Lo i).toQ ≤ (L1236Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1236Hwhi : ∀ i, ((L1236Hi i).toQ : ℝ) - ((L1236Cq i).toQ : ℝ) ≤ ((L1236Wq i).toQ : ℝ) := by
  intro i
  have h : (L1236Hi i).toQ - (L1236Cq i).toQ ≤ (L1236Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1236Ctx : NLCtx L1236Cert :=
  mkCtx L1236Cert L1236Hlo L1236Hhi L1236Hwlo L1236Hwhi

/-- **The packed terminal accepts `L1236`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1236Term : pCheckTerm L1236W L1236Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1236TermPos : ∀ x ∈ L1236Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1236Ctx) L1236W_le L1236W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1236Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1236Shape pshapes_len)
    L1236Shape hpos hfoldPS L1236Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1236Bank {x : Fin 6 → ℝ} (hx : x ∈ L1236Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1236TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1237 -/

def L1237Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1237Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1237Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1237Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1237Cert : NLICert6 := mkRad2Cert L1237Lo L1237Hi L1237Cq L1237Wq

def L1237W : Fin 6 → PInt := rad2W L1237Cert

theorem L1237W_le : ∀ i, (L1237Cert.wq i).toQ ≤ (L1237W i).toQ := rad2W_le _

theorem L1237W_nonneg : ∀ i, 0 ≤ (L1237Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1237Wq i).toQ := by fin_cases i <;> norm_num [L1237Wq, QR.toQ]
  exact h

theorem L1237Shape : L1237Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1237Hlo : ∀ i, ((L1237Lo i).toQ : ℝ) ≤ ((L1237Cq i).toQ : ℝ) := by
  intro i
  have h : (L1237Lo i).toQ ≤ (L1237Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1237Hhi : ∀ i, ((L1237Cq i).toQ : ℝ) ≤ ((L1237Hi i).toQ : ℝ) := by
  intro i
  have h : (L1237Cq i).toQ ≤ (L1237Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1237Hwlo : ∀ i, ((L1237Cq i).toQ : ℝ) - ((L1237Lo i).toQ : ℝ) ≤ ((L1237Wq i).toQ : ℝ) := by
  intro i
  have h : (L1237Cq i).toQ - (L1237Lo i).toQ ≤ (L1237Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1237Hwhi : ∀ i, ((L1237Hi i).toQ : ℝ) - ((L1237Cq i).toQ : ℝ) ≤ ((L1237Wq i).toQ : ℝ) := by
  intro i
  have h : (L1237Hi i).toQ - (L1237Cq i).toQ ≤ (L1237Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1237Ctx : NLCtx L1237Cert :=
  mkCtx L1237Cert L1237Hlo L1237Hhi L1237Hwlo L1237Hwhi

/-- **The packed terminal accepts `L1237`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1237Term : pCheckTerm L1237W L1237Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1237TermPos : ∀ x ∈ L1237Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1237Ctx) L1237W_le L1237W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1237Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1237Shape pshapes_len)
    L1237Shape hpos hfoldPS L1237Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1237Bank {x : Fin 6 → ℝ} (hx : x ∈ L1237Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1237TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1238 -/

def L1238Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1238Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1238Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1238Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1238Cert : NLICert6 := mkRad2Cert L1238Lo L1238Hi L1238Cq L1238Wq

def L1238W : Fin 6 → PInt := rad2W L1238Cert

theorem L1238W_le : ∀ i, (L1238Cert.wq i).toQ ≤ (L1238W i).toQ := rad2W_le _

theorem L1238W_nonneg : ∀ i, 0 ≤ (L1238Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1238Wq i).toQ := by fin_cases i <;> norm_num [L1238Wq, QR.toQ]
  exact h

theorem L1238Shape : L1238Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1238Hlo : ∀ i, ((L1238Lo i).toQ : ℝ) ≤ ((L1238Cq i).toQ : ℝ) := by
  intro i
  have h : (L1238Lo i).toQ ≤ (L1238Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1238Hhi : ∀ i, ((L1238Cq i).toQ : ℝ) ≤ ((L1238Hi i).toQ : ℝ) := by
  intro i
  have h : (L1238Cq i).toQ ≤ (L1238Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1238Hwlo : ∀ i, ((L1238Cq i).toQ : ℝ) - ((L1238Lo i).toQ : ℝ) ≤ ((L1238Wq i).toQ : ℝ) := by
  intro i
  have h : (L1238Cq i).toQ - (L1238Lo i).toQ ≤ (L1238Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1238Hwhi : ∀ i, ((L1238Hi i).toQ : ℝ) - ((L1238Cq i).toQ : ℝ) ≤ ((L1238Wq i).toQ : ℝ) := by
  intro i
  have h : (L1238Hi i).toQ - (L1238Cq i).toQ ≤ (L1238Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1238Ctx : NLCtx L1238Cert :=
  mkCtx L1238Cert L1238Hlo L1238Hhi L1238Hwlo L1238Hwhi

/-- **The packed terminal accepts `L1238`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1238Term : pCheckTerm L1238W L1238Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1238TermPos : ∀ x ∈ L1238Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1238Ctx) L1238W_le L1238W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1238Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1238Shape pshapes_len)
    L1238Shape hpos hfoldPS L1238Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1238Bank {x : Fin 6 → ℝ} (hx : x ∈ L1238Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1238TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1239 -/

def L1239Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1239Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1239Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1239Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1239Cert : NLICert6 := mkRad2Cert L1239Lo L1239Hi L1239Cq L1239Wq

def L1239W : Fin 6 → PInt := rad2W L1239Cert

theorem L1239W_le : ∀ i, (L1239Cert.wq i).toQ ≤ (L1239W i).toQ := rad2W_le _

theorem L1239W_nonneg : ∀ i, 0 ≤ (L1239Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1239Wq i).toQ := by fin_cases i <;> norm_num [L1239Wq, QR.toQ]
  exact h

theorem L1239Shape : L1239Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1239Hlo : ∀ i, ((L1239Lo i).toQ : ℝ) ≤ ((L1239Cq i).toQ : ℝ) := by
  intro i
  have h : (L1239Lo i).toQ ≤ (L1239Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1239Hhi : ∀ i, ((L1239Cq i).toQ : ℝ) ≤ ((L1239Hi i).toQ : ℝ) := by
  intro i
  have h : (L1239Cq i).toQ ≤ (L1239Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1239Hwlo : ∀ i, ((L1239Cq i).toQ : ℝ) - ((L1239Lo i).toQ : ℝ) ≤ ((L1239Wq i).toQ : ℝ) := by
  intro i
  have h : (L1239Cq i).toQ - (L1239Lo i).toQ ≤ (L1239Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1239Hwhi : ∀ i, ((L1239Hi i).toQ : ℝ) - ((L1239Cq i).toQ : ℝ) ≤ ((L1239Wq i).toQ : ℝ) := by
  intro i
  have h : (L1239Hi i).toQ - (L1239Cq i).toQ ≤ (L1239Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1239Ctx : NLCtx L1239Cert :=
  mkCtx L1239Cert L1239Hlo L1239Hhi L1239Hwlo L1239Hwhi

/-- **The packed terminal accepts `L1239`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1239Term : pCheckTerm L1239W L1239Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1239TermPos : ∀ x ∈ L1239Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1239Ctx) L1239W_le L1239W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1239Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1239Shape pshapes_len)
    L1239Shape hpos hfoldPS L1239Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1239Bank {x : Fin 6 → ℝ} (hx : x ∈ L1239Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1239TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1240 -/

def L1240Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1240Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1240Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1240Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1240Cert : NLICert6 := mkRad2Cert L1240Lo L1240Hi L1240Cq L1240Wq

def L1240W : Fin 6 → PInt := rad2W L1240Cert

theorem L1240W_le : ∀ i, (L1240Cert.wq i).toQ ≤ (L1240W i).toQ := rad2W_le _

theorem L1240W_nonneg : ∀ i, 0 ≤ (L1240Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1240Wq i).toQ := by fin_cases i <;> norm_num [L1240Wq, QR.toQ]
  exact h

theorem L1240Shape : L1240Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1240Hlo : ∀ i, ((L1240Lo i).toQ : ℝ) ≤ ((L1240Cq i).toQ : ℝ) := by
  intro i
  have h : (L1240Lo i).toQ ≤ (L1240Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1240Hhi : ∀ i, ((L1240Cq i).toQ : ℝ) ≤ ((L1240Hi i).toQ : ℝ) := by
  intro i
  have h : (L1240Cq i).toQ ≤ (L1240Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1240Hwlo : ∀ i, ((L1240Cq i).toQ : ℝ) - ((L1240Lo i).toQ : ℝ) ≤ ((L1240Wq i).toQ : ℝ) := by
  intro i
  have h : (L1240Cq i).toQ - (L1240Lo i).toQ ≤ (L1240Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1240Hwhi : ∀ i, ((L1240Hi i).toQ : ℝ) - ((L1240Cq i).toQ : ℝ) ≤ ((L1240Wq i).toQ : ℝ) := by
  intro i
  have h : (L1240Hi i).toQ - (L1240Cq i).toQ ≤ (L1240Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1240Ctx : NLCtx L1240Cert :=
  mkCtx L1240Cert L1240Hlo L1240Hhi L1240Hwlo L1240Hwhi

/-- **The packed terminal accepts `L1240`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1240Term : pCheckTerm L1240W L1240Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1240TermPos : ∀ x ∈ L1240Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1240Ctx) L1240W_le L1240W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1240Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1240Shape pshapes_len)
    L1240Shape hpos hfoldPS L1240Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1240Bank {x : Fin 6 → ℝ} (hx : x ∈ L1240Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1240TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1241 -/

def L1241Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1241Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1241Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1241Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1241Cert : NLICert6 := mkRad2Cert L1241Lo L1241Hi L1241Cq L1241Wq

def L1241W : Fin 6 → PInt := rad2W L1241Cert

theorem L1241W_le : ∀ i, (L1241Cert.wq i).toQ ≤ (L1241W i).toQ := rad2W_le _

theorem L1241W_nonneg : ∀ i, 0 ≤ (L1241Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1241Wq i).toQ := by fin_cases i <;> norm_num [L1241Wq, QR.toQ]
  exact h

theorem L1241Shape : L1241Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1241Hlo : ∀ i, ((L1241Lo i).toQ : ℝ) ≤ ((L1241Cq i).toQ : ℝ) := by
  intro i
  have h : (L1241Lo i).toQ ≤ (L1241Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1241Hhi : ∀ i, ((L1241Cq i).toQ : ℝ) ≤ ((L1241Hi i).toQ : ℝ) := by
  intro i
  have h : (L1241Cq i).toQ ≤ (L1241Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1241Hwlo : ∀ i, ((L1241Cq i).toQ : ℝ) - ((L1241Lo i).toQ : ℝ) ≤ ((L1241Wq i).toQ : ℝ) := by
  intro i
  have h : (L1241Cq i).toQ - (L1241Lo i).toQ ≤ (L1241Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1241Hwhi : ∀ i, ((L1241Hi i).toQ : ℝ) - ((L1241Cq i).toQ : ℝ) ≤ ((L1241Wq i).toQ : ℝ) := by
  intro i
  have h : (L1241Hi i).toQ - (L1241Cq i).toQ ≤ (L1241Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1241Ctx : NLCtx L1241Cert :=
  mkCtx L1241Cert L1241Hlo L1241Hhi L1241Hwlo L1241Hwhi

/-- **The packed terminal accepts `L1241`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1241Term : pCheckTerm L1241W L1241Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1241TermPos : ∀ x ∈ L1241Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1241Ctx) L1241W_le L1241W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1241Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1241Shape pshapes_len)
    L1241Shape hpos hfoldPS L1241Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1241Bank {x : Fin 6 → ℝ} (hx : x ∈ L1241Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1241TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1242 -/

def L1242Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1242Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1242Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1242Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1242Cert : NLICert6 := mkRad2Cert L1242Lo L1242Hi L1242Cq L1242Wq

def L1242W : Fin 6 → PInt := rad2W L1242Cert

theorem L1242W_le : ∀ i, (L1242Cert.wq i).toQ ≤ (L1242W i).toQ := rad2W_le _

theorem L1242W_nonneg : ∀ i, 0 ≤ (L1242Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1242Wq i).toQ := by fin_cases i <;> norm_num [L1242Wq, QR.toQ]
  exact h

theorem L1242Shape : L1242Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1242Hlo : ∀ i, ((L1242Lo i).toQ : ℝ) ≤ ((L1242Cq i).toQ : ℝ) := by
  intro i
  have h : (L1242Lo i).toQ ≤ (L1242Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1242Hhi : ∀ i, ((L1242Cq i).toQ : ℝ) ≤ ((L1242Hi i).toQ : ℝ) := by
  intro i
  have h : (L1242Cq i).toQ ≤ (L1242Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1242Hwlo : ∀ i, ((L1242Cq i).toQ : ℝ) - ((L1242Lo i).toQ : ℝ) ≤ ((L1242Wq i).toQ : ℝ) := by
  intro i
  have h : (L1242Cq i).toQ - (L1242Lo i).toQ ≤ (L1242Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1242Hwhi : ∀ i, ((L1242Hi i).toQ : ℝ) - ((L1242Cq i).toQ : ℝ) ≤ ((L1242Wq i).toQ : ℝ) := by
  intro i
  have h : (L1242Hi i).toQ - (L1242Cq i).toQ ≤ (L1242Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1242Ctx : NLCtx L1242Cert :=
  mkCtx L1242Cert L1242Hlo L1242Hhi L1242Hwlo L1242Hwhi

/-- **The packed terminal accepts `L1242`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1242Term : pCheckTerm L1242W L1242Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1242TermPos : ∀ x ∈ L1242Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1242Ctx) L1242W_le L1242W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1242Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1242Shape pshapes_len)
    L1242Shape hpos hfoldPS L1242Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1242Bank {x : Fin 6 → ℝ} (hx : x ∈ L1242Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1242TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1243 -/

def L1243Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1243Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1243Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1243Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1243Cert : NLICert6 := mkRad2Cert L1243Lo L1243Hi L1243Cq L1243Wq

def L1243W : Fin 6 → PInt := rad2W L1243Cert

theorem L1243W_le : ∀ i, (L1243Cert.wq i).toQ ≤ (L1243W i).toQ := rad2W_le _

theorem L1243W_nonneg : ∀ i, 0 ≤ (L1243Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1243Wq i).toQ := by fin_cases i <;> norm_num [L1243Wq, QR.toQ]
  exact h

theorem L1243Shape : L1243Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1243Hlo : ∀ i, ((L1243Lo i).toQ : ℝ) ≤ ((L1243Cq i).toQ : ℝ) := by
  intro i
  have h : (L1243Lo i).toQ ≤ (L1243Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1243Hhi : ∀ i, ((L1243Cq i).toQ : ℝ) ≤ ((L1243Hi i).toQ : ℝ) := by
  intro i
  have h : (L1243Cq i).toQ ≤ (L1243Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1243Hwlo : ∀ i, ((L1243Cq i).toQ : ℝ) - ((L1243Lo i).toQ : ℝ) ≤ ((L1243Wq i).toQ : ℝ) := by
  intro i
  have h : (L1243Cq i).toQ - (L1243Lo i).toQ ≤ (L1243Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1243Hwhi : ∀ i, ((L1243Hi i).toQ : ℝ) - ((L1243Cq i).toQ : ℝ) ≤ ((L1243Wq i).toQ : ℝ) := by
  intro i
  have h : (L1243Hi i).toQ - (L1243Cq i).toQ ≤ (L1243Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1243Ctx : NLCtx L1243Cert :=
  mkCtx L1243Cert L1243Hlo L1243Hhi L1243Hwlo L1243Hwhi

/-- **The packed terminal accepts `L1243`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1243Term : pCheckTerm L1243W L1243Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1243TermPos : ∀ x ∈ L1243Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1243Ctx) L1243W_le L1243W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1243Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1243Shape pshapes_len)
    L1243Shape hpos hfoldPS L1243Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1243Bank {x : Fin 6 → ℝ} (hx : x ∈ L1243Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1243TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1244 -/

def L1244Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1244Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1244Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1244Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1244Cert : NLICert6 := mkRad2Cert L1244Lo L1244Hi L1244Cq L1244Wq

def L1244W : Fin 6 → PInt := rad2W L1244Cert

theorem L1244W_le : ∀ i, (L1244Cert.wq i).toQ ≤ (L1244W i).toQ := rad2W_le _

theorem L1244W_nonneg : ∀ i, 0 ≤ (L1244Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1244Wq i).toQ := by fin_cases i <;> norm_num [L1244Wq, QR.toQ]
  exact h

theorem L1244Shape : L1244Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1244Hlo : ∀ i, ((L1244Lo i).toQ : ℝ) ≤ ((L1244Cq i).toQ : ℝ) := by
  intro i
  have h : (L1244Lo i).toQ ≤ (L1244Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1244Hhi : ∀ i, ((L1244Cq i).toQ : ℝ) ≤ ((L1244Hi i).toQ : ℝ) := by
  intro i
  have h : (L1244Cq i).toQ ≤ (L1244Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1244Hwlo : ∀ i, ((L1244Cq i).toQ : ℝ) - ((L1244Lo i).toQ : ℝ) ≤ ((L1244Wq i).toQ : ℝ) := by
  intro i
  have h : (L1244Cq i).toQ - (L1244Lo i).toQ ≤ (L1244Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1244Hwhi : ∀ i, ((L1244Hi i).toQ : ℝ) - ((L1244Cq i).toQ : ℝ) ≤ ((L1244Wq i).toQ : ℝ) := by
  intro i
  have h : (L1244Hi i).toQ - (L1244Cq i).toQ ≤ (L1244Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1244Ctx : NLCtx L1244Cert :=
  mkCtx L1244Cert L1244Hlo L1244Hhi L1244Hwlo L1244Hwhi

/-- **The packed terminal accepts `L1244`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1244Term : pCheckTerm L1244W L1244Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1244TermPos : ∀ x ∈ L1244Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1244Ctx) L1244W_le L1244W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1244Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1244Shape pshapes_len)
    L1244Shape hpos hfoldPS L1244Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1244Bank {x : Fin 6 → ℝ} (hx : x ∈ L1244Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1244TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1245 -/

def L1245Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1245Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1245Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1245Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1245Cert : NLICert6 := mkRad2Cert L1245Lo L1245Hi L1245Cq L1245Wq

def L1245W : Fin 6 → PInt := rad2W L1245Cert

theorem L1245W_le : ∀ i, (L1245Cert.wq i).toQ ≤ (L1245W i).toQ := rad2W_le _

theorem L1245W_nonneg : ∀ i, 0 ≤ (L1245Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1245Wq i).toQ := by fin_cases i <;> norm_num [L1245Wq, QR.toQ]
  exact h

theorem L1245Shape : L1245Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1245Hlo : ∀ i, ((L1245Lo i).toQ : ℝ) ≤ ((L1245Cq i).toQ : ℝ) := by
  intro i
  have h : (L1245Lo i).toQ ≤ (L1245Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1245Hhi : ∀ i, ((L1245Cq i).toQ : ℝ) ≤ ((L1245Hi i).toQ : ℝ) := by
  intro i
  have h : (L1245Cq i).toQ ≤ (L1245Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1245Hwlo : ∀ i, ((L1245Cq i).toQ : ℝ) - ((L1245Lo i).toQ : ℝ) ≤ ((L1245Wq i).toQ : ℝ) := by
  intro i
  have h : (L1245Cq i).toQ - (L1245Lo i).toQ ≤ (L1245Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1245Hwhi : ∀ i, ((L1245Hi i).toQ : ℝ) - ((L1245Cq i).toQ : ℝ) ≤ ((L1245Wq i).toQ : ℝ) := by
  intro i
  have h : (L1245Hi i).toQ - (L1245Cq i).toQ ≤ (L1245Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1245Ctx : NLCtx L1245Cert :=
  mkCtx L1245Cert L1245Hlo L1245Hhi L1245Hwlo L1245Hwhi

/-- **The packed terminal accepts `L1245`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1245Term : pCheckTerm L1245W L1245Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1245TermPos : ∀ x ∈ L1245Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1245Ctx) L1245W_le L1245W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1245Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1245Shape pshapes_len)
    L1245Shape hpos hfoldPS L1245Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1245Bank {x : Fin 6 → ℝ} (hx : x ∈ L1245Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1245TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1246 -/

def L1246Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1246Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1246Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1246Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1246Cert : NLICert6 := mkRad2Cert L1246Lo L1246Hi L1246Cq L1246Wq

def L1246W : Fin 6 → PInt := rad2W L1246Cert

theorem L1246W_le : ∀ i, (L1246Cert.wq i).toQ ≤ (L1246W i).toQ := rad2W_le _

theorem L1246W_nonneg : ∀ i, 0 ≤ (L1246Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1246Wq i).toQ := by fin_cases i <;> norm_num [L1246Wq, QR.toQ]
  exact h

theorem L1246Shape : L1246Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1246Hlo : ∀ i, ((L1246Lo i).toQ : ℝ) ≤ ((L1246Cq i).toQ : ℝ) := by
  intro i
  have h : (L1246Lo i).toQ ≤ (L1246Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1246Hhi : ∀ i, ((L1246Cq i).toQ : ℝ) ≤ ((L1246Hi i).toQ : ℝ) := by
  intro i
  have h : (L1246Cq i).toQ ≤ (L1246Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1246Hwlo : ∀ i, ((L1246Cq i).toQ : ℝ) - ((L1246Lo i).toQ : ℝ) ≤ ((L1246Wq i).toQ : ℝ) := by
  intro i
  have h : (L1246Cq i).toQ - (L1246Lo i).toQ ≤ (L1246Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1246Hwhi : ∀ i, ((L1246Hi i).toQ : ℝ) - ((L1246Cq i).toQ : ℝ) ≤ ((L1246Wq i).toQ : ℝ) := by
  intro i
  have h : (L1246Hi i).toQ - (L1246Cq i).toQ ≤ (L1246Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1246Ctx : NLCtx L1246Cert :=
  mkCtx L1246Cert L1246Hlo L1246Hhi L1246Hwlo L1246Hwhi

/-- **The packed terminal accepts `L1246`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1246Term : pCheckTerm L1246W L1246Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1246TermPos : ∀ x ∈ L1246Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1246Ctx) L1246W_le L1246W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1246Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1246Shape pshapes_len)
    L1246Shape hpos hfoldPS L1246Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1246Bank {x : Fin 6 → ℝ} (hx : x ∈ L1246Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1246TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1247 -/

def L1247Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1247Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1247Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1247Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1247Cert : NLICert6 := mkRad2Cert L1247Lo L1247Hi L1247Cq L1247Wq

def L1247W : Fin 6 → PInt := rad2W L1247Cert

theorem L1247W_le : ∀ i, (L1247Cert.wq i).toQ ≤ (L1247W i).toQ := rad2W_le _

theorem L1247W_nonneg : ∀ i, 0 ≤ (L1247Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1247Wq i).toQ := by fin_cases i <;> norm_num [L1247Wq, QR.toQ]
  exact h

theorem L1247Shape : L1247Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1247Hlo : ∀ i, ((L1247Lo i).toQ : ℝ) ≤ ((L1247Cq i).toQ : ℝ) := by
  intro i
  have h : (L1247Lo i).toQ ≤ (L1247Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1247Hhi : ∀ i, ((L1247Cq i).toQ : ℝ) ≤ ((L1247Hi i).toQ : ℝ) := by
  intro i
  have h : (L1247Cq i).toQ ≤ (L1247Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1247Hwlo : ∀ i, ((L1247Cq i).toQ : ℝ) - ((L1247Lo i).toQ : ℝ) ≤ ((L1247Wq i).toQ : ℝ) := by
  intro i
  have h : (L1247Cq i).toQ - (L1247Lo i).toQ ≤ (L1247Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1247Hwhi : ∀ i, ((L1247Hi i).toQ : ℝ) - ((L1247Cq i).toQ : ℝ) ≤ ((L1247Wq i).toQ : ℝ) := by
  intro i
  have h : (L1247Hi i).toQ - (L1247Cq i).toQ ≤ (L1247Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1247Ctx : NLCtx L1247Cert :=
  mkCtx L1247Cert L1247Hlo L1247Hhi L1247Hwlo L1247Hwhi

/-- **The packed terminal accepts `L1247`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1247Term : pCheckTerm L1247W L1247Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1247TermPos : ∀ x ∈ L1247Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1247Ctx) L1247W_le L1247W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1247Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1247Shape pshapes_len)
    L1247Shape hpos hfoldPS L1247Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1247Bank {x : Fin 6 → ℝ} (hx : x ∈ L1247Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1247TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
