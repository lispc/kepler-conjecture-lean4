/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_201 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3216 -/

def L3216Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3216Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3216Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3216Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3216Cert : NLICert6 := mkRad2Cert L3216Lo L3216Hi L3216Cq L3216Wq

def L3216W : Fin 6 → PInt := rad2W L3216Cert

theorem L3216W_le : ∀ i, (L3216Cert.wq i).toQ ≤ (L3216W i).toQ := rad2W_le _

theorem L3216W_nonneg : ∀ i, 0 ≤ (L3216Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3216Wq i).toQ := by fin_cases i <;> norm_num [L3216Wq, QR.toQ]
  exact h

theorem L3216Shape : L3216Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3216Hlo : ∀ i, ((L3216Lo i).toQ : ℝ) ≤ ((L3216Cq i).toQ : ℝ) := by
  intro i
  have h : (L3216Lo i).toQ ≤ (L3216Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3216Hhi : ∀ i, ((L3216Cq i).toQ : ℝ) ≤ ((L3216Hi i).toQ : ℝ) := by
  intro i
  have h : (L3216Cq i).toQ ≤ (L3216Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3216Hwlo : ∀ i, ((L3216Cq i).toQ : ℝ) - ((L3216Lo i).toQ : ℝ) ≤ ((L3216Wq i).toQ : ℝ) := by
  intro i
  have h : (L3216Cq i).toQ - (L3216Lo i).toQ ≤ (L3216Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3216Hwhi : ∀ i, ((L3216Hi i).toQ : ℝ) - ((L3216Cq i).toQ : ℝ) ≤ ((L3216Wq i).toQ : ℝ) := by
  intro i
  have h : (L3216Hi i).toQ - (L3216Cq i).toQ ≤ (L3216Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3216Ctx : NLCtx L3216Cert :=
  mkCtx L3216Cert L3216Hlo L3216Hhi L3216Hwlo L3216Hwhi

/-- **The packed terminal accepts `L3216`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3216Term : pCheckTerm L3216W L3216Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3216TermPos : ∀ x ∈ L3216Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3216Ctx) L3216W_le L3216W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3216Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3216Shape pshapes_len)
    L3216Shape hpos hfoldPS L3216Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3216Bank {x : Fin 6 → ℝ} (hx : x ∈ L3216Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3216TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3217 -/

def L3217Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3217Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3217Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3217Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3217Cert : NLICert6 := mkRad2Cert L3217Lo L3217Hi L3217Cq L3217Wq

def L3217W : Fin 6 → PInt := rad2W L3217Cert

theorem L3217W_le : ∀ i, (L3217Cert.wq i).toQ ≤ (L3217W i).toQ := rad2W_le _

theorem L3217W_nonneg : ∀ i, 0 ≤ (L3217Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3217Wq i).toQ := by fin_cases i <;> norm_num [L3217Wq, QR.toQ]
  exact h

theorem L3217Shape : L3217Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3217Hlo : ∀ i, ((L3217Lo i).toQ : ℝ) ≤ ((L3217Cq i).toQ : ℝ) := by
  intro i
  have h : (L3217Lo i).toQ ≤ (L3217Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3217Hhi : ∀ i, ((L3217Cq i).toQ : ℝ) ≤ ((L3217Hi i).toQ : ℝ) := by
  intro i
  have h : (L3217Cq i).toQ ≤ (L3217Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3217Hwlo : ∀ i, ((L3217Cq i).toQ : ℝ) - ((L3217Lo i).toQ : ℝ) ≤ ((L3217Wq i).toQ : ℝ) := by
  intro i
  have h : (L3217Cq i).toQ - (L3217Lo i).toQ ≤ (L3217Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3217Hwhi : ∀ i, ((L3217Hi i).toQ : ℝ) - ((L3217Cq i).toQ : ℝ) ≤ ((L3217Wq i).toQ : ℝ) := by
  intro i
  have h : (L3217Hi i).toQ - (L3217Cq i).toQ ≤ (L3217Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3217Ctx : NLCtx L3217Cert :=
  mkCtx L3217Cert L3217Hlo L3217Hhi L3217Hwlo L3217Hwhi

/-- **The packed terminal accepts `L3217`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3217Term : pCheckTerm L3217W L3217Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3217TermPos : ∀ x ∈ L3217Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3217Ctx) L3217W_le L3217W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3217Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3217Shape pshapes_len)
    L3217Shape hpos hfoldPS L3217Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3217Bank {x : Fin 6 → ℝ} (hx : x ∈ L3217Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3217TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3218 -/

def L3218Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3218Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3218Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3218Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3218Cert : NLICert6 := mkRad2Cert L3218Lo L3218Hi L3218Cq L3218Wq

def L3218W : Fin 6 → PInt := rad2W L3218Cert

theorem L3218W_le : ∀ i, (L3218Cert.wq i).toQ ≤ (L3218W i).toQ := rad2W_le _

theorem L3218W_nonneg : ∀ i, 0 ≤ (L3218Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3218Wq i).toQ := by fin_cases i <;> norm_num [L3218Wq, QR.toQ]
  exact h

theorem L3218Shape : L3218Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3218Hlo : ∀ i, ((L3218Lo i).toQ : ℝ) ≤ ((L3218Cq i).toQ : ℝ) := by
  intro i
  have h : (L3218Lo i).toQ ≤ (L3218Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3218Hhi : ∀ i, ((L3218Cq i).toQ : ℝ) ≤ ((L3218Hi i).toQ : ℝ) := by
  intro i
  have h : (L3218Cq i).toQ ≤ (L3218Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3218Hwlo : ∀ i, ((L3218Cq i).toQ : ℝ) - ((L3218Lo i).toQ : ℝ) ≤ ((L3218Wq i).toQ : ℝ) := by
  intro i
  have h : (L3218Cq i).toQ - (L3218Lo i).toQ ≤ (L3218Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3218Hwhi : ∀ i, ((L3218Hi i).toQ : ℝ) - ((L3218Cq i).toQ : ℝ) ≤ ((L3218Wq i).toQ : ℝ) := by
  intro i
  have h : (L3218Hi i).toQ - (L3218Cq i).toQ ≤ (L3218Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3218Ctx : NLCtx L3218Cert :=
  mkCtx L3218Cert L3218Hlo L3218Hhi L3218Hwlo L3218Hwhi

/-- **The packed terminal accepts `L3218`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3218Term : pCheckTerm L3218W L3218Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3218TermPos : ∀ x ∈ L3218Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3218Ctx) L3218W_le L3218W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3218Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3218Shape pshapes_len)
    L3218Shape hpos hfoldPS L3218Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3218Bank {x : Fin 6 → ℝ} (hx : x ∈ L3218Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3218TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3219 -/

def L3219Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3219Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3219Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3219Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3219Cert : NLICert6 := mkRad2Cert L3219Lo L3219Hi L3219Cq L3219Wq

def L3219W : Fin 6 → PInt := rad2W L3219Cert

theorem L3219W_le : ∀ i, (L3219Cert.wq i).toQ ≤ (L3219W i).toQ := rad2W_le _

theorem L3219W_nonneg : ∀ i, 0 ≤ (L3219Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3219Wq i).toQ := by fin_cases i <;> norm_num [L3219Wq, QR.toQ]
  exact h

theorem L3219Shape : L3219Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3219Hlo : ∀ i, ((L3219Lo i).toQ : ℝ) ≤ ((L3219Cq i).toQ : ℝ) := by
  intro i
  have h : (L3219Lo i).toQ ≤ (L3219Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3219Hhi : ∀ i, ((L3219Cq i).toQ : ℝ) ≤ ((L3219Hi i).toQ : ℝ) := by
  intro i
  have h : (L3219Cq i).toQ ≤ (L3219Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3219Hwlo : ∀ i, ((L3219Cq i).toQ : ℝ) - ((L3219Lo i).toQ : ℝ) ≤ ((L3219Wq i).toQ : ℝ) := by
  intro i
  have h : (L3219Cq i).toQ - (L3219Lo i).toQ ≤ (L3219Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3219Hwhi : ∀ i, ((L3219Hi i).toQ : ℝ) - ((L3219Cq i).toQ : ℝ) ≤ ((L3219Wq i).toQ : ℝ) := by
  intro i
  have h : (L3219Hi i).toQ - (L3219Cq i).toQ ≤ (L3219Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3219Ctx : NLCtx L3219Cert :=
  mkCtx L3219Cert L3219Hlo L3219Hhi L3219Hwlo L3219Hwhi

/-- **The packed terminal accepts `L3219`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3219Term : pCheckTerm L3219W L3219Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3219TermPos : ∀ x ∈ L3219Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3219Ctx) L3219W_le L3219W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3219Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3219Shape pshapes_len)
    L3219Shape hpos hfoldPS L3219Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3219Bank {x : Fin 6 → ℝ} (hx : x ∈ L3219Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3219TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3220 -/

def L3220Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3220Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3220Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3220Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3220Cert : NLICert6 := mkRad2Cert L3220Lo L3220Hi L3220Cq L3220Wq

def L3220W : Fin 6 → PInt := rad2W L3220Cert

theorem L3220W_le : ∀ i, (L3220Cert.wq i).toQ ≤ (L3220W i).toQ := rad2W_le _

theorem L3220W_nonneg : ∀ i, 0 ≤ (L3220Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3220Wq i).toQ := by fin_cases i <;> norm_num [L3220Wq, QR.toQ]
  exact h

theorem L3220Shape : L3220Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3220Hlo : ∀ i, ((L3220Lo i).toQ : ℝ) ≤ ((L3220Cq i).toQ : ℝ) := by
  intro i
  have h : (L3220Lo i).toQ ≤ (L3220Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3220Hhi : ∀ i, ((L3220Cq i).toQ : ℝ) ≤ ((L3220Hi i).toQ : ℝ) := by
  intro i
  have h : (L3220Cq i).toQ ≤ (L3220Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3220Hwlo : ∀ i, ((L3220Cq i).toQ : ℝ) - ((L3220Lo i).toQ : ℝ) ≤ ((L3220Wq i).toQ : ℝ) := by
  intro i
  have h : (L3220Cq i).toQ - (L3220Lo i).toQ ≤ (L3220Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3220Hwhi : ∀ i, ((L3220Hi i).toQ : ℝ) - ((L3220Cq i).toQ : ℝ) ≤ ((L3220Wq i).toQ : ℝ) := by
  intro i
  have h : (L3220Hi i).toQ - (L3220Cq i).toQ ≤ (L3220Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3220Ctx : NLCtx L3220Cert :=
  mkCtx L3220Cert L3220Hlo L3220Hhi L3220Hwlo L3220Hwhi

/-- **The packed terminal accepts `L3220`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3220Term : pCheckTerm L3220W L3220Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3220TermPos : ∀ x ∈ L3220Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3220Ctx) L3220W_le L3220W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3220Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3220Shape pshapes_len)
    L3220Shape hpos hfoldPS L3220Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3220Bank {x : Fin 6 → ℝ} (hx : x ∈ L3220Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3220TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3221 -/

def L3221Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3221Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3221Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3221Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3221Cert : NLICert6 := mkRad2Cert L3221Lo L3221Hi L3221Cq L3221Wq

def L3221W : Fin 6 → PInt := rad2W L3221Cert

theorem L3221W_le : ∀ i, (L3221Cert.wq i).toQ ≤ (L3221W i).toQ := rad2W_le _

theorem L3221W_nonneg : ∀ i, 0 ≤ (L3221Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3221Wq i).toQ := by fin_cases i <;> norm_num [L3221Wq, QR.toQ]
  exact h

theorem L3221Shape : L3221Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3221Hlo : ∀ i, ((L3221Lo i).toQ : ℝ) ≤ ((L3221Cq i).toQ : ℝ) := by
  intro i
  have h : (L3221Lo i).toQ ≤ (L3221Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3221Hhi : ∀ i, ((L3221Cq i).toQ : ℝ) ≤ ((L3221Hi i).toQ : ℝ) := by
  intro i
  have h : (L3221Cq i).toQ ≤ (L3221Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3221Hwlo : ∀ i, ((L3221Cq i).toQ : ℝ) - ((L3221Lo i).toQ : ℝ) ≤ ((L3221Wq i).toQ : ℝ) := by
  intro i
  have h : (L3221Cq i).toQ - (L3221Lo i).toQ ≤ (L3221Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3221Hwhi : ∀ i, ((L3221Hi i).toQ : ℝ) - ((L3221Cq i).toQ : ℝ) ≤ ((L3221Wq i).toQ : ℝ) := by
  intro i
  have h : (L3221Hi i).toQ - (L3221Cq i).toQ ≤ (L3221Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3221Ctx : NLCtx L3221Cert :=
  mkCtx L3221Cert L3221Hlo L3221Hhi L3221Hwlo L3221Hwhi

/-- **The packed terminal accepts `L3221`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3221Term : pCheckTerm L3221W L3221Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3221TermPos : ∀ x ∈ L3221Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3221Ctx) L3221W_le L3221W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3221Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3221Shape pshapes_len)
    L3221Shape hpos hfoldPS L3221Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3221Bank {x : Fin 6 → ℝ} (hx : x ∈ L3221Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3221TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3222 -/

def L3222Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3222Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3222Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3222Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3222Cert : NLICert6 := mkRad2Cert L3222Lo L3222Hi L3222Cq L3222Wq

def L3222W : Fin 6 → PInt := rad2W L3222Cert

theorem L3222W_le : ∀ i, (L3222Cert.wq i).toQ ≤ (L3222W i).toQ := rad2W_le _

theorem L3222W_nonneg : ∀ i, 0 ≤ (L3222Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3222Wq i).toQ := by fin_cases i <;> norm_num [L3222Wq, QR.toQ]
  exact h

theorem L3222Shape : L3222Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3222Hlo : ∀ i, ((L3222Lo i).toQ : ℝ) ≤ ((L3222Cq i).toQ : ℝ) := by
  intro i
  have h : (L3222Lo i).toQ ≤ (L3222Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3222Hhi : ∀ i, ((L3222Cq i).toQ : ℝ) ≤ ((L3222Hi i).toQ : ℝ) := by
  intro i
  have h : (L3222Cq i).toQ ≤ (L3222Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3222Hwlo : ∀ i, ((L3222Cq i).toQ : ℝ) - ((L3222Lo i).toQ : ℝ) ≤ ((L3222Wq i).toQ : ℝ) := by
  intro i
  have h : (L3222Cq i).toQ - (L3222Lo i).toQ ≤ (L3222Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3222Hwhi : ∀ i, ((L3222Hi i).toQ : ℝ) - ((L3222Cq i).toQ : ℝ) ≤ ((L3222Wq i).toQ : ℝ) := by
  intro i
  have h : (L3222Hi i).toQ - (L3222Cq i).toQ ≤ (L3222Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3222Ctx : NLCtx L3222Cert :=
  mkCtx L3222Cert L3222Hlo L3222Hhi L3222Hwlo L3222Hwhi

/-- **The packed terminal accepts `L3222`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3222Term : pCheckTerm L3222W L3222Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3222TermPos : ∀ x ∈ L3222Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3222Ctx) L3222W_le L3222W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3222Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3222Shape pshapes_len)
    L3222Shape hpos hfoldPS L3222Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3222Bank {x : Fin 6 → ℝ} (hx : x ∈ L3222Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3222TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3223 -/

def L3223Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3223Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3223Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(208691 : Int), 99999⟩]
def L3223Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3223Cert : NLICert6 := mkRad2Cert L3223Lo L3223Hi L3223Cq L3223Wq

def L3223W : Fin 6 → PInt := rad2W L3223Cert

theorem L3223W_le : ∀ i, (L3223Cert.wq i).toQ ≤ (L3223W i).toQ := rad2W_le _

theorem L3223W_nonneg : ∀ i, 0 ≤ (L3223Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3223Wq i).toQ := by fin_cases i <;> norm_num [L3223Wq, QR.toQ]
  exact h

theorem L3223Shape : L3223Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3223Hlo : ∀ i, ((L3223Lo i).toQ : ℝ) ≤ ((L3223Cq i).toQ : ℝ) := by
  intro i
  have h : (L3223Lo i).toQ ≤ (L3223Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3223Hhi : ∀ i, ((L3223Cq i).toQ : ℝ) ≤ ((L3223Hi i).toQ : ℝ) := by
  intro i
  have h : (L3223Cq i).toQ ≤ (L3223Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3223Hwlo : ∀ i, ((L3223Cq i).toQ : ℝ) - ((L3223Lo i).toQ : ℝ) ≤ ((L3223Wq i).toQ : ℝ) := by
  intro i
  have h : (L3223Cq i).toQ - (L3223Lo i).toQ ≤ (L3223Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3223Hwhi : ∀ i, ((L3223Hi i).toQ : ℝ) - ((L3223Cq i).toQ : ℝ) ≤ ((L3223Wq i).toQ : ℝ) := by
  intro i
  have h : (L3223Hi i).toQ - (L3223Cq i).toQ ≤ (L3223Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3223Ctx : NLCtx L3223Cert :=
  mkCtx L3223Cert L3223Hlo L3223Hhi L3223Hwlo L3223Hwhi

/-- **The packed terminal accepts `L3223`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3223Term : pCheckTerm L3223W L3223Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3223TermPos : ∀ x ∈ L3223Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3223Ctx) L3223W_le L3223W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3223Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3223Shape pshapes_len)
    L3223Shape hpos hfoldPS L3223Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3223Bank {x : Fin 6 → ℝ} (hx : x ∈ L3223Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3223TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3224 -/

def L3224Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3224Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3224Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3224Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3224Cert : NLICert6 := mkRad2Cert L3224Lo L3224Hi L3224Cq L3224Wq

def L3224W : Fin 6 → PInt := rad2W L3224Cert

theorem L3224W_le : ∀ i, (L3224Cert.wq i).toQ ≤ (L3224W i).toQ := rad2W_le _

theorem L3224W_nonneg : ∀ i, 0 ≤ (L3224Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3224Wq i).toQ := by fin_cases i <;> norm_num [L3224Wq, QR.toQ]
  exact h

theorem L3224Shape : L3224Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3224Hlo : ∀ i, ((L3224Lo i).toQ : ℝ) ≤ ((L3224Cq i).toQ : ℝ) := by
  intro i
  have h : (L3224Lo i).toQ ≤ (L3224Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3224Hhi : ∀ i, ((L3224Cq i).toQ : ℝ) ≤ ((L3224Hi i).toQ : ℝ) := by
  intro i
  have h : (L3224Cq i).toQ ≤ (L3224Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3224Hwlo : ∀ i, ((L3224Cq i).toQ : ℝ) - ((L3224Lo i).toQ : ℝ) ≤ ((L3224Wq i).toQ : ℝ) := by
  intro i
  have h : (L3224Cq i).toQ - (L3224Lo i).toQ ≤ (L3224Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3224Hwhi : ∀ i, ((L3224Hi i).toQ : ℝ) - ((L3224Cq i).toQ : ℝ) ≤ ((L3224Wq i).toQ : ℝ) := by
  intro i
  have h : (L3224Hi i).toQ - (L3224Cq i).toQ ≤ (L3224Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3224Ctx : NLCtx L3224Cert :=
  mkCtx L3224Cert L3224Hlo L3224Hhi L3224Hwlo L3224Hwhi

/-- **The packed terminal accepts `L3224`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3224Term : pCheckTerm L3224W L3224Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3224TermPos : ∀ x ∈ L3224Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3224Ctx) L3224W_le L3224W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3224Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3224Shape pshapes_len)
    L3224Shape hpos hfoldPS L3224Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3224Bank {x : Fin 6 → ℝ} (hx : x ∈ L3224Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3224TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3225 -/

def L3225Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3225Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3225Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3225Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3225Cert : NLICert6 := mkRad2Cert L3225Lo L3225Hi L3225Cq L3225Wq

def L3225W : Fin 6 → PInt := rad2W L3225Cert

theorem L3225W_le : ∀ i, (L3225Cert.wq i).toQ ≤ (L3225W i).toQ := rad2W_le _

theorem L3225W_nonneg : ∀ i, 0 ≤ (L3225Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3225Wq i).toQ := by fin_cases i <;> norm_num [L3225Wq, QR.toQ]
  exact h

theorem L3225Shape : L3225Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3225Hlo : ∀ i, ((L3225Lo i).toQ : ℝ) ≤ ((L3225Cq i).toQ : ℝ) := by
  intro i
  have h : (L3225Lo i).toQ ≤ (L3225Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3225Hhi : ∀ i, ((L3225Cq i).toQ : ℝ) ≤ ((L3225Hi i).toQ : ℝ) := by
  intro i
  have h : (L3225Cq i).toQ ≤ (L3225Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3225Hwlo : ∀ i, ((L3225Cq i).toQ : ℝ) - ((L3225Lo i).toQ : ℝ) ≤ ((L3225Wq i).toQ : ℝ) := by
  intro i
  have h : (L3225Cq i).toQ - (L3225Lo i).toQ ≤ (L3225Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3225Hwhi : ∀ i, ((L3225Hi i).toQ : ℝ) - ((L3225Cq i).toQ : ℝ) ≤ ((L3225Wq i).toQ : ℝ) := by
  intro i
  have h : (L3225Hi i).toQ - (L3225Cq i).toQ ≤ (L3225Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3225Ctx : NLCtx L3225Cert :=
  mkCtx L3225Cert L3225Hlo L3225Hhi L3225Hwlo L3225Hwhi

/-- **The packed terminal accepts `L3225`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3225Term : pCheckTerm L3225W L3225Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3225TermPos : ∀ x ∈ L3225Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3225Ctx) L3225W_le L3225W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3225Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3225Shape pshapes_len)
    L3225Shape hpos hfoldPS L3225Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3225Bank {x : Fin 6 → ℝ} (hx : x ∈ L3225Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3225TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3226 -/

def L3226Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3226Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3226Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3226Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3226Cert : NLICert6 := mkRad2Cert L3226Lo L3226Hi L3226Cq L3226Wq

def L3226W : Fin 6 → PInt := rad2W L3226Cert

theorem L3226W_le : ∀ i, (L3226Cert.wq i).toQ ≤ (L3226W i).toQ := rad2W_le _

theorem L3226W_nonneg : ∀ i, 0 ≤ (L3226Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3226Wq i).toQ := by fin_cases i <;> norm_num [L3226Wq, QR.toQ]
  exact h

theorem L3226Shape : L3226Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3226Hlo : ∀ i, ((L3226Lo i).toQ : ℝ) ≤ ((L3226Cq i).toQ : ℝ) := by
  intro i
  have h : (L3226Lo i).toQ ≤ (L3226Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3226Hhi : ∀ i, ((L3226Cq i).toQ : ℝ) ≤ ((L3226Hi i).toQ : ℝ) := by
  intro i
  have h : (L3226Cq i).toQ ≤ (L3226Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3226Hwlo : ∀ i, ((L3226Cq i).toQ : ℝ) - ((L3226Lo i).toQ : ℝ) ≤ ((L3226Wq i).toQ : ℝ) := by
  intro i
  have h : (L3226Cq i).toQ - (L3226Lo i).toQ ≤ (L3226Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3226Hwhi : ∀ i, ((L3226Hi i).toQ : ℝ) - ((L3226Cq i).toQ : ℝ) ≤ ((L3226Wq i).toQ : ℝ) := by
  intro i
  have h : (L3226Hi i).toQ - (L3226Cq i).toQ ≤ (L3226Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3226Ctx : NLCtx L3226Cert :=
  mkCtx L3226Cert L3226Hlo L3226Hhi L3226Hwlo L3226Hwhi

/-- **The packed terminal accepts `L3226`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3226Term : pCheckTerm L3226W L3226Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3226TermPos : ∀ x ∈ L3226Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3226Ctx) L3226W_le L3226W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3226Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3226Shape pshapes_len)
    L3226Shape hpos hfoldPS L3226Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3226Bank {x : Fin 6 → ℝ} (hx : x ∈ L3226Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3226TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3227 -/

def L3227Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3227Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3227Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3227Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3227Cert : NLICert6 := mkRad2Cert L3227Lo L3227Hi L3227Cq L3227Wq

def L3227W : Fin 6 → PInt := rad2W L3227Cert

theorem L3227W_le : ∀ i, (L3227Cert.wq i).toQ ≤ (L3227W i).toQ := rad2W_le _

theorem L3227W_nonneg : ∀ i, 0 ≤ (L3227Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3227Wq i).toQ := by fin_cases i <;> norm_num [L3227Wq, QR.toQ]
  exact h

theorem L3227Shape : L3227Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3227Hlo : ∀ i, ((L3227Lo i).toQ : ℝ) ≤ ((L3227Cq i).toQ : ℝ) := by
  intro i
  have h : (L3227Lo i).toQ ≤ (L3227Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3227Hhi : ∀ i, ((L3227Cq i).toQ : ℝ) ≤ ((L3227Hi i).toQ : ℝ) := by
  intro i
  have h : (L3227Cq i).toQ ≤ (L3227Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3227Hwlo : ∀ i, ((L3227Cq i).toQ : ℝ) - ((L3227Lo i).toQ : ℝ) ≤ ((L3227Wq i).toQ : ℝ) := by
  intro i
  have h : (L3227Cq i).toQ - (L3227Lo i).toQ ≤ (L3227Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3227Hwhi : ∀ i, ((L3227Hi i).toQ : ℝ) - ((L3227Cq i).toQ : ℝ) ≤ ((L3227Wq i).toQ : ℝ) := by
  intro i
  have h : (L3227Hi i).toQ - (L3227Cq i).toQ ≤ (L3227Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3227Ctx : NLCtx L3227Cert :=
  mkCtx L3227Cert L3227Hlo L3227Hhi L3227Hwlo L3227Hwhi

/-- **The packed terminal accepts `L3227`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3227Term : pCheckTerm L3227W L3227Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3227TermPos : ∀ x ∈ L3227Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3227Ctx) L3227W_le L3227W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3227Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3227Shape pshapes_len)
    L3227Shape hpos hfoldPS L3227Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3227Bank {x : Fin 6 → ℝ} (hx : x ∈ L3227Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3227TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3228 -/

def L3228Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3228Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3228Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3228Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3228Cert : NLICert6 := mkRad2Cert L3228Lo L3228Hi L3228Cq L3228Wq

def L3228W : Fin 6 → PInt := rad2W L3228Cert

theorem L3228W_le : ∀ i, (L3228Cert.wq i).toQ ≤ (L3228W i).toQ := rad2W_le _

theorem L3228W_nonneg : ∀ i, 0 ≤ (L3228Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3228Wq i).toQ := by fin_cases i <;> norm_num [L3228Wq, QR.toQ]
  exact h

theorem L3228Shape : L3228Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3228Hlo : ∀ i, ((L3228Lo i).toQ : ℝ) ≤ ((L3228Cq i).toQ : ℝ) := by
  intro i
  have h : (L3228Lo i).toQ ≤ (L3228Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3228Hhi : ∀ i, ((L3228Cq i).toQ : ℝ) ≤ ((L3228Hi i).toQ : ℝ) := by
  intro i
  have h : (L3228Cq i).toQ ≤ (L3228Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3228Hwlo : ∀ i, ((L3228Cq i).toQ : ℝ) - ((L3228Lo i).toQ : ℝ) ≤ ((L3228Wq i).toQ : ℝ) := by
  intro i
  have h : (L3228Cq i).toQ - (L3228Lo i).toQ ≤ (L3228Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3228Hwhi : ∀ i, ((L3228Hi i).toQ : ℝ) - ((L3228Cq i).toQ : ℝ) ≤ ((L3228Wq i).toQ : ℝ) := by
  intro i
  have h : (L3228Hi i).toQ - (L3228Cq i).toQ ≤ (L3228Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3228Ctx : NLCtx L3228Cert :=
  mkCtx L3228Cert L3228Hlo L3228Hhi L3228Hwlo L3228Hwhi

/-- **The packed terminal accepts `L3228`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3228Term : pCheckTerm L3228W L3228Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3228TermPos : ∀ x ∈ L3228Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3228Ctx) L3228W_le L3228W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3228Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3228Shape pshapes_len)
    L3228Shape hpos hfoldPS L3228Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3228Bank {x : Fin 6 → ℝ} (hx : x ∈ L3228Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3228TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3229 -/

def L3229Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3229Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3229Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3229Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3229Cert : NLICert6 := mkRad2Cert L3229Lo L3229Hi L3229Cq L3229Wq

def L3229W : Fin 6 → PInt := rad2W L3229Cert

theorem L3229W_le : ∀ i, (L3229Cert.wq i).toQ ≤ (L3229W i).toQ := rad2W_le _

theorem L3229W_nonneg : ∀ i, 0 ≤ (L3229Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3229Wq i).toQ := by fin_cases i <;> norm_num [L3229Wq, QR.toQ]
  exact h

theorem L3229Shape : L3229Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3229Hlo : ∀ i, ((L3229Lo i).toQ : ℝ) ≤ ((L3229Cq i).toQ : ℝ) := by
  intro i
  have h : (L3229Lo i).toQ ≤ (L3229Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3229Hhi : ∀ i, ((L3229Cq i).toQ : ℝ) ≤ ((L3229Hi i).toQ : ℝ) := by
  intro i
  have h : (L3229Cq i).toQ ≤ (L3229Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3229Hwlo : ∀ i, ((L3229Cq i).toQ : ℝ) - ((L3229Lo i).toQ : ℝ) ≤ ((L3229Wq i).toQ : ℝ) := by
  intro i
  have h : (L3229Cq i).toQ - (L3229Lo i).toQ ≤ (L3229Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3229Hwhi : ∀ i, ((L3229Hi i).toQ : ℝ) - ((L3229Cq i).toQ : ℝ) ≤ ((L3229Wq i).toQ : ℝ) := by
  intro i
  have h : (L3229Hi i).toQ - (L3229Cq i).toQ ≤ (L3229Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3229Ctx : NLCtx L3229Cert :=
  mkCtx L3229Cert L3229Hlo L3229Hhi L3229Hwlo L3229Hwhi

/-- **The packed terminal accepts `L3229`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3229Term : pCheckTerm L3229W L3229Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3229TermPos : ∀ x ∈ L3229Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3229Ctx) L3229W_le L3229W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3229Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3229Shape pshapes_len)
    L3229Shape hpos hfoldPS L3229Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3229Bank {x : Fin 6 → ℝ} (hx : x ∈ L3229Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3229TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3230 -/

def L3230Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3230Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3230Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3230Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3230Cert : NLICert6 := mkRad2Cert L3230Lo L3230Hi L3230Cq L3230Wq

def L3230W : Fin 6 → PInt := rad2W L3230Cert

theorem L3230W_le : ∀ i, (L3230Cert.wq i).toQ ≤ (L3230W i).toQ := rad2W_le _

theorem L3230W_nonneg : ∀ i, 0 ≤ (L3230Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3230Wq i).toQ := by fin_cases i <;> norm_num [L3230Wq, QR.toQ]
  exact h

theorem L3230Shape : L3230Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3230Hlo : ∀ i, ((L3230Lo i).toQ : ℝ) ≤ ((L3230Cq i).toQ : ℝ) := by
  intro i
  have h : (L3230Lo i).toQ ≤ (L3230Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3230Hhi : ∀ i, ((L3230Cq i).toQ : ℝ) ≤ ((L3230Hi i).toQ : ℝ) := by
  intro i
  have h : (L3230Cq i).toQ ≤ (L3230Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3230Hwlo : ∀ i, ((L3230Cq i).toQ : ℝ) - ((L3230Lo i).toQ : ℝ) ≤ ((L3230Wq i).toQ : ℝ) := by
  intro i
  have h : (L3230Cq i).toQ - (L3230Lo i).toQ ≤ (L3230Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3230Hwhi : ∀ i, ((L3230Hi i).toQ : ℝ) - ((L3230Cq i).toQ : ℝ) ≤ ((L3230Wq i).toQ : ℝ) := by
  intro i
  have h : (L3230Hi i).toQ - (L3230Cq i).toQ ≤ (L3230Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3230Ctx : NLCtx L3230Cert :=
  mkCtx L3230Cert L3230Hlo L3230Hhi L3230Hwlo L3230Hwhi

/-- **The packed terminal accepts `L3230`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3230Term : pCheckTerm L3230W L3230Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3230TermPos : ∀ x ∈ L3230Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3230Ctx) L3230W_le L3230W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3230Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3230Shape pshapes_len)
    L3230Shape hpos hfoldPS L3230Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3230Bank {x : Fin 6 → ℝ} (hx : x ∈ L3230Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3230TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3231 -/

def L3231Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3231Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3231Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3231Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3231Cert : NLICert6 := mkRad2Cert L3231Lo L3231Hi L3231Cq L3231Wq

def L3231W : Fin 6 → PInt := rad2W L3231Cert

theorem L3231W_le : ∀ i, (L3231Cert.wq i).toQ ≤ (L3231W i).toQ := rad2W_le _

theorem L3231W_nonneg : ∀ i, 0 ≤ (L3231Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3231Wq i).toQ := by fin_cases i <;> norm_num [L3231Wq, QR.toQ]
  exact h

theorem L3231Shape : L3231Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3231Hlo : ∀ i, ((L3231Lo i).toQ : ℝ) ≤ ((L3231Cq i).toQ : ℝ) := by
  intro i
  have h : (L3231Lo i).toQ ≤ (L3231Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3231Hhi : ∀ i, ((L3231Cq i).toQ : ℝ) ≤ ((L3231Hi i).toQ : ℝ) := by
  intro i
  have h : (L3231Cq i).toQ ≤ (L3231Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3231Hwlo : ∀ i, ((L3231Cq i).toQ : ℝ) - ((L3231Lo i).toQ : ℝ) ≤ ((L3231Wq i).toQ : ℝ) := by
  intro i
  have h : (L3231Cq i).toQ - (L3231Lo i).toQ ≤ (L3231Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3231Hwhi : ∀ i, ((L3231Hi i).toQ : ℝ) - ((L3231Cq i).toQ : ℝ) ≤ ((L3231Wq i).toQ : ℝ) := by
  intro i
  have h : (L3231Hi i).toQ - (L3231Cq i).toQ ≤ (L3231Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3231Ctx : NLCtx L3231Cert :=
  mkCtx L3231Cert L3231Hlo L3231Hhi L3231Hwlo L3231Hwhi

/-- **The packed terminal accepts `L3231`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3231Term : pCheckTerm L3231W L3231Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3231TermPos : ∀ x ∈ L3231Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3231Ctx) L3231W_le L3231W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3231Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3231Shape pshapes_len)
    L3231Shape hpos hfoldPS L3231Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3231Bank {x : Fin 6 → ℝ} (hx : x ∈ L3231Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3231TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
