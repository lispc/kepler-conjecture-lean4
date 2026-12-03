/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_210 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3360 -/

def L3360Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3360Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3360Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3360Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3360Cert : NLICert6 := mkRad2Cert L3360Lo L3360Hi L3360Cq L3360Wq

def L3360W : Fin 6 → PInt := rad2W L3360Cert

theorem L3360W_le : ∀ i, (L3360Cert.wq i).toQ ≤ (L3360W i).toQ := rad2W_le _

theorem L3360W_nonneg : ∀ i, 0 ≤ (L3360Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3360Wq i).toQ := by fin_cases i <;> norm_num [L3360Wq, QR.toQ]
  exact h

theorem L3360Shape : L3360Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3360Hlo : ∀ i, ((L3360Lo i).toQ : ℝ) ≤ ((L3360Cq i).toQ : ℝ) := by
  intro i
  have h : (L3360Lo i).toQ ≤ (L3360Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3360Hhi : ∀ i, ((L3360Cq i).toQ : ℝ) ≤ ((L3360Hi i).toQ : ℝ) := by
  intro i
  have h : (L3360Cq i).toQ ≤ (L3360Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3360Hwlo : ∀ i, ((L3360Cq i).toQ : ℝ) - ((L3360Lo i).toQ : ℝ) ≤ ((L3360Wq i).toQ : ℝ) := by
  intro i
  have h : (L3360Cq i).toQ - (L3360Lo i).toQ ≤ (L3360Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3360Hwhi : ∀ i, ((L3360Hi i).toQ : ℝ) - ((L3360Cq i).toQ : ℝ) ≤ ((L3360Wq i).toQ : ℝ) := by
  intro i
  have h : (L3360Hi i).toQ - (L3360Cq i).toQ ≤ (L3360Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3360Ctx : NLCtx L3360Cert :=
  mkCtx L3360Cert L3360Hlo L3360Hhi L3360Hwlo L3360Hwhi

/-- **The packed terminal accepts `L3360`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3360Term : pCheckTerm L3360W L3360Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3360TermPos : ∀ x ∈ L3360Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3360Ctx) L3360W_le L3360W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3360Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3360Shape pshapes_len)
    L3360Shape hpos hfoldPS L3360Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3360Bank {x : Fin 6 → ℝ} (hx : x ∈ L3360Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3360TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3361 -/

def L3361Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3361Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3361Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3361Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3361Cert : NLICert6 := mkRad2Cert L3361Lo L3361Hi L3361Cq L3361Wq

def L3361W : Fin 6 → PInt := rad2W L3361Cert

theorem L3361W_le : ∀ i, (L3361Cert.wq i).toQ ≤ (L3361W i).toQ := rad2W_le _

theorem L3361W_nonneg : ∀ i, 0 ≤ (L3361Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3361Wq i).toQ := by fin_cases i <;> norm_num [L3361Wq, QR.toQ]
  exact h

theorem L3361Shape : L3361Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3361Hlo : ∀ i, ((L3361Lo i).toQ : ℝ) ≤ ((L3361Cq i).toQ : ℝ) := by
  intro i
  have h : (L3361Lo i).toQ ≤ (L3361Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3361Hhi : ∀ i, ((L3361Cq i).toQ : ℝ) ≤ ((L3361Hi i).toQ : ℝ) := by
  intro i
  have h : (L3361Cq i).toQ ≤ (L3361Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3361Hwlo : ∀ i, ((L3361Cq i).toQ : ℝ) - ((L3361Lo i).toQ : ℝ) ≤ ((L3361Wq i).toQ : ℝ) := by
  intro i
  have h : (L3361Cq i).toQ - (L3361Lo i).toQ ≤ (L3361Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3361Hwhi : ∀ i, ((L3361Hi i).toQ : ℝ) - ((L3361Cq i).toQ : ℝ) ≤ ((L3361Wq i).toQ : ℝ) := by
  intro i
  have h : (L3361Hi i).toQ - (L3361Cq i).toQ ≤ (L3361Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3361Ctx : NLCtx L3361Cert :=
  mkCtx L3361Cert L3361Hlo L3361Hhi L3361Hwlo L3361Hwhi

/-- **The packed terminal accepts `L3361`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3361Term : pCheckTerm L3361W L3361Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3361TermPos : ∀ x ∈ L3361Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3361Ctx) L3361W_le L3361W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3361Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3361Shape pshapes_len)
    L3361Shape hpos hfoldPS L3361Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3361Bank {x : Fin 6 → ℝ} (hx : x ∈ L3361Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3361TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3362 -/

def L3362Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3362Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3362Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3362Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3362Cert : NLICert6 := mkRad2Cert L3362Lo L3362Hi L3362Cq L3362Wq

def L3362W : Fin 6 → PInt := rad2W L3362Cert

theorem L3362W_le : ∀ i, (L3362Cert.wq i).toQ ≤ (L3362W i).toQ := rad2W_le _

theorem L3362W_nonneg : ∀ i, 0 ≤ (L3362Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3362Wq i).toQ := by fin_cases i <;> norm_num [L3362Wq, QR.toQ]
  exact h

theorem L3362Shape : L3362Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3362Hlo : ∀ i, ((L3362Lo i).toQ : ℝ) ≤ ((L3362Cq i).toQ : ℝ) := by
  intro i
  have h : (L3362Lo i).toQ ≤ (L3362Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3362Hhi : ∀ i, ((L3362Cq i).toQ : ℝ) ≤ ((L3362Hi i).toQ : ℝ) := by
  intro i
  have h : (L3362Cq i).toQ ≤ (L3362Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3362Hwlo : ∀ i, ((L3362Cq i).toQ : ℝ) - ((L3362Lo i).toQ : ℝ) ≤ ((L3362Wq i).toQ : ℝ) := by
  intro i
  have h : (L3362Cq i).toQ - (L3362Lo i).toQ ≤ (L3362Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3362Hwhi : ∀ i, ((L3362Hi i).toQ : ℝ) - ((L3362Cq i).toQ : ℝ) ≤ ((L3362Wq i).toQ : ℝ) := by
  intro i
  have h : (L3362Hi i).toQ - (L3362Cq i).toQ ≤ (L3362Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3362Ctx : NLCtx L3362Cert :=
  mkCtx L3362Cert L3362Hlo L3362Hhi L3362Hwlo L3362Hwhi

/-- **The packed terminal accepts `L3362`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3362Term : pCheckTerm L3362W L3362Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3362TermPos : ∀ x ∈ L3362Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3362Ctx) L3362W_le L3362W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3362Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3362Shape pshapes_len)
    L3362Shape hpos hfoldPS L3362Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3362Bank {x : Fin 6 → ℝ} (hx : x ∈ L3362Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3362TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3363 -/

def L3363Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3363Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3363Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3363Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3363Cert : NLICert6 := mkRad2Cert L3363Lo L3363Hi L3363Cq L3363Wq

def L3363W : Fin 6 → PInt := rad2W L3363Cert

theorem L3363W_le : ∀ i, (L3363Cert.wq i).toQ ≤ (L3363W i).toQ := rad2W_le _

theorem L3363W_nonneg : ∀ i, 0 ≤ (L3363Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3363Wq i).toQ := by fin_cases i <;> norm_num [L3363Wq, QR.toQ]
  exact h

theorem L3363Shape : L3363Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3363Hlo : ∀ i, ((L3363Lo i).toQ : ℝ) ≤ ((L3363Cq i).toQ : ℝ) := by
  intro i
  have h : (L3363Lo i).toQ ≤ (L3363Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3363Hhi : ∀ i, ((L3363Cq i).toQ : ℝ) ≤ ((L3363Hi i).toQ : ℝ) := by
  intro i
  have h : (L3363Cq i).toQ ≤ (L3363Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3363Hwlo : ∀ i, ((L3363Cq i).toQ : ℝ) - ((L3363Lo i).toQ : ℝ) ≤ ((L3363Wq i).toQ : ℝ) := by
  intro i
  have h : (L3363Cq i).toQ - (L3363Lo i).toQ ≤ (L3363Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3363Hwhi : ∀ i, ((L3363Hi i).toQ : ℝ) - ((L3363Cq i).toQ : ℝ) ≤ ((L3363Wq i).toQ : ℝ) := by
  intro i
  have h : (L3363Hi i).toQ - (L3363Cq i).toQ ≤ (L3363Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3363Ctx : NLCtx L3363Cert :=
  mkCtx L3363Cert L3363Hlo L3363Hhi L3363Hwlo L3363Hwhi

/-- **The packed terminal accepts `L3363`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3363Term : pCheckTerm L3363W L3363Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3363TermPos : ∀ x ∈ L3363Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3363Ctx) L3363W_le L3363W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3363Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3363Shape pshapes_len)
    L3363Shape hpos hfoldPS L3363Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3363Bank {x : Fin 6 → ℝ} (hx : x ∈ L3363Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3363TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3364 -/

def L3364Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3364Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3364Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3364Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3364Cert : NLICert6 := mkRad2Cert L3364Lo L3364Hi L3364Cq L3364Wq

def L3364W : Fin 6 → PInt := rad2W L3364Cert

theorem L3364W_le : ∀ i, (L3364Cert.wq i).toQ ≤ (L3364W i).toQ := rad2W_le _

theorem L3364W_nonneg : ∀ i, 0 ≤ (L3364Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3364Wq i).toQ := by fin_cases i <;> norm_num [L3364Wq, QR.toQ]
  exact h

theorem L3364Shape : L3364Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3364Hlo : ∀ i, ((L3364Lo i).toQ : ℝ) ≤ ((L3364Cq i).toQ : ℝ) := by
  intro i
  have h : (L3364Lo i).toQ ≤ (L3364Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3364Hhi : ∀ i, ((L3364Cq i).toQ : ℝ) ≤ ((L3364Hi i).toQ : ℝ) := by
  intro i
  have h : (L3364Cq i).toQ ≤ (L3364Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3364Hwlo : ∀ i, ((L3364Cq i).toQ : ℝ) - ((L3364Lo i).toQ : ℝ) ≤ ((L3364Wq i).toQ : ℝ) := by
  intro i
  have h : (L3364Cq i).toQ - (L3364Lo i).toQ ≤ (L3364Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3364Hwhi : ∀ i, ((L3364Hi i).toQ : ℝ) - ((L3364Cq i).toQ : ℝ) ≤ ((L3364Wq i).toQ : ℝ) := by
  intro i
  have h : (L3364Hi i).toQ - (L3364Cq i).toQ ≤ (L3364Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3364Ctx : NLCtx L3364Cert :=
  mkCtx L3364Cert L3364Hlo L3364Hhi L3364Hwlo L3364Hwhi

/-- **The packed terminal accepts `L3364`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3364Term : pCheckTerm L3364W L3364Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3364TermPos : ∀ x ∈ L3364Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3364Ctx) L3364W_le L3364W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3364Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3364Shape pshapes_len)
    L3364Shape hpos hfoldPS L3364Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3364Bank {x : Fin 6 → ℝ} (hx : x ∈ L3364Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3364TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3365 -/

def L3365Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3365Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3365Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3365Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3365Cert : NLICert6 := mkRad2Cert L3365Lo L3365Hi L3365Cq L3365Wq

def L3365W : Fin 6 → PInt := rad2W L3365Cert

theorem L3365W_le : ∀ i, (L3365Cert.wq i).toQ ≤ (L3365W i).toQ := rad2W_le _

theorem L3365W_nonneg : ∀ i, 0 ≤ (L3365Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3365Wq i).toQ := by fin_cases i <;> norm_num [L3365Wq, QR.toQ]
  exact h

theorem L3365Shape : L3365Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3365Hlo : ∀ i, ((L3365Lo i).toQ : ℝ) ≤ ((L3365Cq i).toQ : ℝ) := by
  intro i
  have h : (L3365Lo i).toQ ≤ (L3365Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3365Hhi : ∀ i, ((L3365Cq i).toQ : ℝ) ≤ ((L3365Hi i).toQ : ℝ) := by
  intro i
  have h : (L3365Cq i).toQ ≤ (L3365Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3365Hwlo : ∀ i, ((L3365Cq i).toQ : ℝ) - ((L3365Lo i).toQ : ℝ) ≤ ((L3365Wq i).toQ : ℝ) := by
  intro i
  have h : (L3365Cq i).toQ - (L3365Lo i).toQ ≤ (L3365Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3365Hwhi : ∀ i, ((L3365Hi i).toQ : ℝ) - ((L3365Cq i).toQ : ℝ) ≤ ((L3365Wq i).toQ : ℝ) := by
  intro i
  have h : (L3365Hi i).toQ - (L3365Cq i).toQ ≤ (L3365Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3365Ctx : NLCtx L3365Cert :=
  mkCtx L3365Cert L3365Hlo L3365Hhi L3365Hwlo L3365Hwhi

/-- **The packed terminal accepts `L3365`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3365Term : pCheckTerm L3365W L3365Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3365TermPos : ∀ x ∈ L3365Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3365Ctx) L3365W_le L3365W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3365Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3365Shape pshapes_len)
    L3365Shape hpos hfoldPS L3365Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3365Bank {x : Fin 6 → ℝ} (hx : x ∈ L3365Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3365TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3366 -/

def L3366Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3366Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3366Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3366Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3366Cert : NLICert6 := mkRad2Cert L3366Lo L3366Hi L3366Cq L3366Wq

def L3366W : Fin 6 → PInt := rad2W L3366Cert

theorem L3366W_le : ∀ i, (L3366Cert.wq i).toQ ≤ (L3366W i).toQ := rad2W_le _

theorem L3366W_nonneg : ∀ i, 0 ≤ (L3366Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3366Wq i).toQ := by fin_cases i <;> norm_num [L3366Wq, QR.toQ]
  exact h

theorem L3366Shape : L3366Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3366Hlo : ∀ i, ((L3366Lo i).toQ : ℝ) ≤ ((L3366Cq i).toQ : ℝ) := by
  intro i
  have h : (L3366Lo i).toQ ≤ (L3366Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3366Hhi : ∀ i, ((L3366Cq i).toQ : ℝ) ≤ ((L3366Hi i).toQ : ℝ) := by
  intro i
  have h : (L3366Cq i).toQ ≤ (L3366Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3366Hwlo : ∀ i, ((L3366Cq i).toQ : ℝ) - ((L3366Lo i).toQ : ℝ) ≤ ((L3366Wq i).toQ : ℝ) := by
  intro i
  have h : (L3366Cq i).toQ - (L3366Lo i).toQ ≤ (L3366Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3366Hwhi : ∀ i, ((L3366Hi i).toQ : ℝ) - ((L3366Cq i).toQ : ℝ) ≤ ((L3366Wq i).toQ : ℝ) := by
  intro i
  have h : (L3366Hi i).toQ - (L3366Cq i).toQ ≤ (L3366Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3366Ctx : NLCtx L3366Cert :=
  mkCtx L3366Cert L3366Hlo L3366Hhi L3366Hwlo L3366Hwhi

/-- **The packed terminal accepts `L3366`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3366Term : pCheckTerm L3366W L3366Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3366TermPos : ∀ x ∈ L3366Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3366Ctx) L3366W_le L3366W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3366Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3366Shape pshapes_len)
    L3366Shape hpos hfoldPS L3366Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3366Bank {x : Fin 6 → ℝ} (hx : x ∈ L3366Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3366TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3367 -/

def L3367Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3367Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3367Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3367Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3367Cert : NLICert6 := mkRad2Cert L3367Lo L3367Hi L3367Cq L3367Wq

def L3367W : Fin 6 → PInt := rad2W L3367Cert

theorem L3367W_le : ∀ i, (L3367Cert.wq i).toQ ≤ (L3367W i).toQ := rad2W_le _

theorem L3367W_nonneg : ∀ i, 0 ≤ (L3367Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3367Wq i).toQ := by fin_cases i <;> norm_num [L3367Wq, QR.toQ]
  exact h

theorem L3367Shape : L3367Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3367Hlo : ∀ i, ((L3367Lo i).toQ : ℝ) ≤ ((L3367Cq i).toQ : ℝ) := by
  intro i
  have h : (L3367Lo i).toQ ≤ (L3367Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3367Hhi : ∀ i, ((L3367Cq i).toQ : ℝ) ≤ ((L3367Hi i).toQ : ℝ) := by
  intro i
  have h : (L3367Cq i).toQ ≤ (L3367Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3367Hwlo : ∀ i, ((L3367Cq i).toQ : ℝ) - ((L3367Lo i).toQ : ℝ) ≤ ((L3367Wq i).toQ : ℝ) := by
  intro i
  have h : (L3367Cq i).toQ - (L3367Lo i).toQ ≤ (L3367Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3367Hwhi : ∀ i, ((L3367Hi i).toQ : ℝ) - ((L3367Cq i).toQ : ℝ) ≤ ((L3367Wq i).toQ : ℝ) := by
  intro i
  have h : (L3367Hi i).toQ - (L3367Cq i).toQ ≤ (L3367Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3367Ctx : NLCtx L3367Cert :=
  mkCtx L3367Cert L3367Hlo L3367Hhi L3367Hwlo L3367Hwhi

/-- **The packed terminal accepts `L3367`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3367Term : pCheckTerm L3367W L3367Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3367TermPos : ∀ x ∈ L3367Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3367Ctx) L3367W_le L3367W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3367Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3367Shape pshapes_len)
    L3367Shape hpos hfoldPS L3367Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3367Bank {x : Fin 6 → ℝ} (hx : x ∈ L3367Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3367TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3368 -/

def L3368Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3368Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3368Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3368Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3368Cert : NLICert6 := mkRad2Cert L3368Lo L3368Hi L3368Cq L3368Wq

def L3368W : Fin 6 → PInt := rad2W L3368Cert

theorem L3368W_le : ∀ i, (L3368Cert.wq i).toQ ≤ (L3368W i).toQ := rad2W_le _

theorem L3368W_nonneg : ∀ i, 0 ≤ (L3368Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3368Wq i).toQ := by fin_cases i <;> norm_num [L3368Wq, QR.toQ]
  exact h

theorem L3368Shape : L3368Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3368Hlo : ∀ i, ((L3368Lo i).toQ : ℝ) ≤ ((L3368Cq i).toQ : ℝ) := by
  intro i
  have h : (L3368Lo i).toQ ≤ (L3368Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3368Hhi : ∀ i, ((L3368Cq i).toQ : ℝ) ≤ ((L3368Hi i).toQ : ℝ) := by
  intro i
  have h : (L3368Cq i).toQ ≤ (L3368Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3368Hwlo : ∀ i, ((L3368Cq i).toQ : ℝ) - ((L3368Lo i).toQ : ℝ) ≤ ((L3368Wq i).toQ : ℝ) := by
  intro i
  have h : (L3368Cq i).toQ - (L3368Lo i).toQ ≤ (L3368Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3368Hwhi : ∀ i, ((L3368Hi i).toQ : ℝ) - ((L3368Cq i).toQ : ℝ) ≤ ((L3368Wq i).toQ : ℝ) := by
  intro i
  have h : (L3368Hi i).toQ - (L3368Cq i).toQ ≤ (L3368Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3368Ctx : NLCtx L3368Cert :=
  mkCtx L3368Cert L3368Hlo L3368Hhi L3368Hwlo L3368Hwhi

/-- **The packed terminal accepts `L3368`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3368Term : pCheckTerm L3368W L3368Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3368TermPos : ∀ x ∈ L3368Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3368Ctx) L3368W_le L3368W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3368Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3368Shape pshapes_len)
    L3368Shape hpos hfoldPS L3368Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3368Bank {x : Fin 6 → ℝ} (hx : x ∈ L3368Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3368TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3369 -/

def L3369Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3369Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3369Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3369Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3369Cert : NLICert6 := mkRad2Cert L3369Lo L3369Hi L3369Cq L3369Wq

def L3369W : Fin 6 → PInt := rad2W L3369Cert

theorem L3369W_le : ∀ i, (L3369Cert.wq i).toQ ≤ (L3369W i).toQ := rad2W_le _

theorem L3369W_nonneg : ∀ i, 0 ≤ (L3369Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3369Wq i).toQ := by fin_cases i <;> norm_num [L3369Wq, QR.toQ]
  exact h

theorem L3369Shape : L3369Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3369Hlo : ∀ i, ((L3369Lo i).toQ : ℝ) ≤ ((L3369Cq i).toQ : ℝ) := by
  intro i
  have h : (L3369Lo i).toQ ≤ (L3369Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3369Hhi : ∀ i, ((L3369Cq i).toQ : ℝ) ≤ ((L3369Hi i).toQ : ℝ) := by
  intro i
  have h : (L3369Cq i).toQ ≤ (L3369Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3369Hwlo : ∀ i, ((L3369Cq i).toQ : ℝ) - ((L3369Lo i).toQ : ℝ) ≤ ((L3369Wq i).toQ : ℝ) := by
  intro i
  have h : (L3369Cq i).toQ - (L3369Lo i).toQ ≤ (L3369Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3369Hwhi : ∀ i, ((L3369Hi i).toQ : ℝ) - ((L3369Cq i).toQ : ℝ) ≤ ((L3369Wq i).toQ : ℝ) := by
  intro i
  have h : (L3369Hi i).toQ - (L3369Cq i).toQ ≤ (L3369Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3369Ctx : NLCtx L3369Cert :=
  mkCtx L3369Cert L3369Hlo L3369Hhi L3369Hwlo L3369Hwhi

/-- **The packed terminal accepts `L3369`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3369Term : pCheckTerm L3369W L3369Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3369TermPos : ∀ x ∈ L3369Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3369Ctx) L3369W_le L3369W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3369Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3369Shape pshapes_len)
    L3369Shape hpos hfoldPS L3369Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3369Bank {x : Fin 6 → ℝ} (hx : x ∈ L3369Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3369TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3370 -/

def L3370Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3370Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3370Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3370Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3370Cert : NLICert6 := mkRad2Cert L3370Lo L3370Hi L3370Cq L3370Wq

def L3370W : Fin 6 → PInt := rad2W L3370Cert

theorem L3370W_le : ∀ i, (L3370Cert.wq i).toQ ≤ (L3370W i).toQ := rad2W_le _

theorem L3370W_nonneg : ∀ i, 0 ≤ (L3370Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3370Wq i).toQ := by fin_cases i <;> norm_num [L3370Wq, QR.toQ]
  exact h

theorem L3370Shape : L3370Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3370Hlo : ∀ i, ((L3370Lo i).toQ : ℝ) ≤ ((L3370Cq i).toQ : ℝ) := by
  intro i
  have h : (L3370Lo i).toQ ≤ (L3370Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3370Hhi : ∀ i, ((L3370Cq i).toQ : ℝ) ≤ ((L3370Hi i).toQ : ℝ) := by
  intro i
  have h : (L3370Cq i).toQ ≤ (L3370Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3370Hwlo : ∀ i, ((L3370Cq i).toQ : ℝ) - ((L3370Lo i).toQ : ℝ) ≤ ((L3370Wq i).toQ : ℝ) := by
  intro i
  have h : (L3370Cq i).toQ - (L3370Lo i).toQ ≤ (L3370Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3370Hwhi : ∀ i, ((L3370Hi i).toQ : ℝ) - ((L3370Cq i).toQ : ℝ) ≤ ((L3370Wq i).toQ : ℝ) := by
  intro i
  have h : (L3370Hi i).toQ - (L3370Cq i).toQ ≤ (L3370Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3370Ctx : NLCtx L3370Cert :=
  mkCtx L3370Cert L3370Hlo L3370Hhi L3370Hwlo L3370Hwhi

/-- **The packed terminal accepts `L3370`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3370Term : pCheckTerm L3370W L3370Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3370TermPos : ∀ x ∈ L3370Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3370Ctx) L3370W_le L3370W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3370Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3370Shape pshapes_len)
    L3370Shape hpos hfoldPS L3370Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3370Bank {x : Fin 6 → ℝ} (hx : x ∈ L3370Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3370TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3371 -/

def L3371Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3371Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3371Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3371Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3371Cert : NLICert6 := mkRad2Cert L3371Lo L3371Hi L3371Cq L3371Wq

def L3371W : Fin 6 → PInt := rad2W L3371Cert

theorem L3371W_le : ∀ i, (L3371Cert.wq i).toQ ≤ (L3371W i).toQ := rad2W_le _

theorem L3371W_nonneg : ∀ i, 0 ≤ (L3371Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3371Wq i).toQ := by fin_cases i <;> norm_num [L3371Wq, QR.toQ]
  exact h

theorem L3371Shape : L3371Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3371Hlo : ∀ i, ((L3371Lo i).toQ : ℝ) ≤ ((L3371Cq i).toQ : ℝ) := by
  intro i
  have h : (L3371Lo i).toQ ≤ (L3371Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3371Hhi : ∀ i, ((L3371Cq i).toQ : ℝ) ≤ ((L3371Hi i).toQ : ℝ) := by
  intro i
  have h : (L3371Cq i).toQ ≤ (L3371Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3371Hwlo : ∀ i, ((L3371Cq i).toQ : ℝ) - ((L3371Lo i).toQ : ℝ) ≤ ((L3371Wq i).toQ : ℝ) := by
  intro i
  have h : (L3371Cq i).toQ - (L3371Lo i).toQ ≤ (L3371Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3371Hwhi : ∀ i, ((L3371Hi i).toQ : ℝ) - ((L3371Cq i).toQ : ℝ) ≤ ((L3371Wq i).toQ : ℝ) := by
  intro i
  have h : (L3371Hi i).toQ - (L3371Cq i).toQ ≤ (L3371Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3371Ctx : NLCtx L3371Cert :=
  mkCtx L3371Cert L3371Hlo L3371Hhi L3371Hwlo L3371Hwhi

/-- **The packed terminal accepts `L3371`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3371Term : pCheckTerm L3371W L3371Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3371TermPos : ∀ x ∈ L3371Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3371Ctx) L3371W_le L3371W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3371Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3371Shape pshapes_len)
    L3371Shape hpos hfoldPS L3371Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3371Bank {x : Fin 6 → ℝ} (hx : x ∈ L3371Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3371TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3372 -/

def L3372Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3372Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3372Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3372Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3372Cert : NLICert6 := mkRad2Cert L3372Lo L3372Hi L3372Cq L3372Wq

def L3372W : Fin 6 → PInt := rad2W L3372Cert

theorem L3372W_le : ∀ i, (L3372Cert.wq i).toQ ≤ (L3372W i).toQ := rad2W_le _

theorem L3372W_nonneg : ∀ i, 0 ≤ (L3372Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3372Wq i).toQ := by fin_cases i <;> norm_num [L3372Wq, QR.toQ]
  exact h

theorem L3372Shape : L3372Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3372Hlo : ∀ i, ((L3372Lo i).toQ : ℝ) ≤ ((L3372Cq i).toQ : ℝ) := by
  intro i
  have h : (L3372Lo i).toQ ≤ (L3372Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3372Hhi : ∀ i, ((L3372Cq i).toQ : ℝ) ≤ ((L3372Hi i).toQ : ℝ) := by
  intro i
  have h : (L3372Cq i).toQ ≤ (L3372Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3372Hwlo : ∀ i, ((L3372Cq i).toQ : ℝ) - ((L3372Lo i).toQ : ℝ) ≤ ((L3372Wq i).toQ : ℝ) := by
  intro i
  have h : (L3372Cq i).toQ - (L3372Lo i).toQ ≤ (L3372Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3372Hwhi : ∀ i, ((L3372Hi i).toQ : ℝ) - ((L3372Cq i).toQ : ℝ) ≤ ((L3372Wq i).toQ : ℝ) := by
  intro i
  have h : (L3372Hi i).toQ - (L3372Cq i).toQ ≤ (L3372Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3372Ctx : NLCtx L3372Cert :=
  mkCtx L3372Cert L3372Hlo L3372Hhi L3372Hwlo L3372Hwhi

/-- **The packed terminal accepts `L3372`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3372Term : pCheckTerm L3372W L3372Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3372TermPos : ∀ x ∈ L3372Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3372Ctx) L3372W_le L3372W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3372Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3372Shape pshapes_len)
    L3372Shape hpos hfoldPS L3372Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3372Bank {x : Fin 6 → ℝ} (hx : x ∈ L3372Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3372TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3373 -/

def L3373Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3373Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3373Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3373Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3373Cert : NLICert6 := mkRad2Cert L3373Lo L3373Hi L3373Cq L3373Wq

def L3373W : Fin 6 → PInt := rad2W L3373Cert

theorem L3373W_le : ∀ i, (L3373Cert.wq i).toQ ≤ (L3373W i).toQ := rad2W_le _

theorem L3373W_nonneg : ∀ i, 0 ≤ (L3373Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3373Wq i).toQ := by fin_cases i <;> norm_num [L3373Wq, QR.toQ]
  exact h

theorem L3373Shape : L3373Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3373Hlo : ∀ i, ((L3373Lo i).toQ : ℝ) ≤ ((L3373Cq i).toQ : ℝ) := by
  intro i
  have h : (L3373Lo i).toQ ≤ (L3373Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3373Hhi : ∀ i, ((L3373Cq i).toQ : ℝ) ≤ ((L3373Hi i).toQ : ℝ) := by
  intro i
  have h : (L3373Cq i).toQ ≤ (L3373Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3373Hwlo : ∀ i, ((L3373Cq i).toQ : ℝ) - ((L3373Lo i).toQ : ℝ) ≤ ((L3373Wq i).toQ : ℝ) := by
  intro i
  have h : (L3373Cq i).toQ - (L3373Lo i).toQ ≤ (L3373Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3373Hwhi : ∀ i, ((L3373Hi i).toQ : ℝ) - ((L3373Cq i).toQ : ℝ) ≤ ((L3373Wq i).toQ : ℝ) := by
  intro i
  have h : (L3373Hi i).toQ - (L3373Cq i).toQ ≤ (L3373Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3373Ctx : NLCtx L3373Cert :=
  mkCtx L3373Cert L3373Hlo L3373Hhi L3373Hwlo L3373Hwhi

/-- **The packed terminal accepts `L3373`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3373Term : pCheckTerm L3373W L3373Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3373TermPos : ∀ x ∈ L3373Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3373Ctx) L3373W_le L3373W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3373Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3373Shape pshapes_len)
    L3373Shape hpos hfoldPS L3373Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3373Bank {x : Fin 6 → ℝ} (hx : x ∈ L3373Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3373TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3374 -/

def L3374Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3374Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3374Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3374Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3374Cert : NLICert6 := mkRad2Cert L3374Lo L3374Hi L3374Cq L3374Wq

def L3374W : Fin 6 → PInt := rad2W L3374Cert

theorem L3374W_le : ∀ i, (L3374Cert.wq i).toQ ≤ (L3374W i).toQ := rad2W_le _

theorem L3374W_nonneg : ∀ i, 0 ≤ (L3374Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3374Wq i).toQ := by fin_cases i <;> norm_num [L3374Wq, QR.toQ]
  exact h

theorem L3374Shape : L3374Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3374Hlo : ∀ i, ((L3374Lo i).toQ : ℝ) ≤ ((L3374Cq i).toQ : ℝ) := by
  intro i
  have h : (L3374Lo i).toQ ≤ (L3374Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3374Hhi : ∀ i, ((L3374Cq i).toQ : ℝ) ≤ ((L3374Hi i).toQ : ℝ) := by
  intro i
  have h : (L3374Cq i).toQ ≤ (L3374Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3374Hwlo : ∀ i, ((L3374Cq i).toQ : ℝ) - ((L3374Lo i).toQ : ℝ) ≤ ((L3374Wq i).toQ : ℝ) := by
  intro i
  have h : (L3374Cq i).toQ - (L3374Lo i).toQ ≤ (L3374Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3374Hwhi : ∀ i, ((L3374Hi i).toQ : ℝ) - ((L3374Cq i).toQ : ℝ) ≤ ((L3374Wq i).toQ : ℝ) := by
  intro i
  have h : (L3374Hi i).toQ - (L3374Cq i).toQ ≤ (L3374Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3374Ctx : NLCtx L3374Cert :=
  mkCtx L3374Cert L3374Hlo L3374Hhi L3374Hwlo L3374Hwhi

/-- **The packed terminal accepts `L3374`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3374Term : pCheckTerm L3374W L3374Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3374TermPos : ∀ x ∈ L3374Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3374Ctx) L3374W_le L3374W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3374Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3374Shape pshapes_len)
    L3374Shape hpos hfoldPS L3374Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3374Bank {x : Fin 6 → ℝ} (hx : x ∈ L3374Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3374TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3375 -/

def L3375Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3375Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3375Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3375Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3375Cert : NLICert6 := mkRad2Cert L3375Lo L3375Hi L3375Cq L3375Wq

def L3375W : Fin 6 → PInt := rad2W L3375Cert

theorem L3375W_le : ∀ i, (L3375Cert.wq i).toQ ≤ (L3375W i).toQ := rad2W_le _

theorem L3375W_nonneg : ∀ i, 0 ≤ (L3375Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3375Wq i).toQ := by fin_cases i <;> norm_num [L3375Wq, QR.toQ]
  exact h

theorem L3375Shape : L3375Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3375Hlo : ∀ i, ((L3375Lo i).toQ : ℝ) ≤ ((L3375Cq i).toQ : ℝ) := by
  intro i
  have h : (L3375Lo i).toQ ≤ (L3375Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3375Hhi : ∀ i, ((L3375Cq i).toQ : ℝ) ≤ ((L3375Hi i).toQ : ℝ) := by
  intro i
  have h : (L3375Cq i).toQ ≤ (L3375Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3375Hwlo : ∀ i, ((L3375Cq i).toQ : ℝ) - ((L3375Lo i).toQ : ℝ) ≤ ((L3375Wq i).toQ : ℝ) := by
  intro i
  have h : (L3375Cq i).toQ - (L3375Lo i).toQ ≤ (L3375Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3375Hwhi : ∀ i, ((L3375Hi i).toQ : ℝ) - ((L3375Cq i).toQ : ℝ) ≤ ((L3375Wq i).toQ : ℝ) := by
  intro i
  have h : (L3375Hi i).toQ - (L3375Cq i).toQ ≤ (L3375Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3375Ctx : NLCtx L3375Cert :=
  mkCtx L3375Cert L3375Hlo L3375Hhi L3375Hwlo L3375Hwhi

/-- **The packed terminal accepts `L3375`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3375Term : pCheckTerm L3375W L3375Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3375TermPos : ∀ x ∈ L3375Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3375Ctx) L3375W_le L3375W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3375Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3375Shape pshapes_len)
    L3375Shape hpos hfoldPS L3375Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3375Bank {x : Fin 6 → ℝ} (hx : x ∈ L3375Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3375TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
