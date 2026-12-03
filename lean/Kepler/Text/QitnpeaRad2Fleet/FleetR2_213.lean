/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_213 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3408 -/

def L3408Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3408Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3408Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3408Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3408Cert : NLICert6 := mkRad2Cert L3408Lo L3408Hi L3408Cq L3408Wq

def L3408W : Fin 6 → PInt := rad2W L3408Cert

theorem L3408W_le : ∀ i, (L3408Cert.wq i).toQ ≤ (L3408W i).toQ := rad2W_le _

theorem L3408W_nonneg : ∀ i, 0 ≤ (L3408Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3408Wq i).toQ := by fin_cases i <;> norm_num [L3408Wq, QR.toQ]
  exact h

theorem L3408Shape : L3408Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3408Hlo : ∀ i, ((L3408Lo i).toQ : ℝ) ≤ ((L3408Cq i).toQ : ℝ) := by
  intro i
  have h : (L3408Lo i).toQ ≤ (L3408Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3408Hhi : ∀ i, ((L3408Cq i).toQ : ℝ) ≤ ((L3408Hi i).toQ : ℝ) := by
  intro i
  have h : (L3408Cq i).toQ ≤ (L3408Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3408Hwlo : ∀ i, ((L3408Cq i).toQ : ℝ) - ((L3408Lo i).toQ : ℝ) ≤ ((L3408Wq i).toQ : ℝ) := by
  intro i
  have h : (L3408Cq i).toQ - (L3408Lo i).toQ ≤ (L3408Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3408Hwhi : ∀ i, ((L3408Hi i).toQ : ℝ) - ((L3408Cq i).toQ : ℝ) ≤ ((L3408Wq i).toQ : ℝ) := by
  intro i
  have h : (L3408Hi i).toQ - (L3408Cq i).toQ ≤ (L3408Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3408Ctx : NLCtx L3408Cert :=
  mkCtx L3408Cert L3408Hlo L3408Hhi L3408Hwlo L3408Hwhi

/-- **The packed terminal accepts `L3408`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3408Term : pCheckTerm L3408W L3408Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3408TermPos : ∀ x ∈ L3408Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3408Ctx) L3408W_le L3408W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3408Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3408Shape pshapes_len)
    L3408Shape hpos hfoldPS L3408Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3408Bank {x : Fin 6 → ℝ} (hx : x ∈ L3408Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3408TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3409 -/

def L3409Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3409Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3409Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3409Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3409Cert : NLICert6 := mkRad2Cert L3409Lo L3409Hi L3409Cq L3409Wq

def L3409W : Fin 6 → PInt := rad2W L3409Cert

theorem L3409W_le : ∀ i, (L3409Cert.wq i).toQ ≤ (L3409W i).toQ := rad2W_le _

theorem L3409W_nonneg : ∀ i, 0 ≤ (L3409Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3409Wq i).toQ := by fin_cases i <;> norm_num [L3409Wq, QR.toQ]
  exact h

theorem L3409Shape : L3409Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3409Hlo : ∀ i, ((L3409Lo i).toQ : ℝ) ≤ ((L3409Cq i).toQ : ℝ) := by
  intro i
  have h : (L3409Lo i).toQ ≤ (L3409Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3409Hhi : ∀ i, ((L3409Cq i).toQ : ℝ) ≤ ((L3409Hi i).toQ : ℝ) := by
  intro i
  have h : (L3409Cq i).toQ ≤ (L3409Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3409Hwlo : ∀ i, ((L3409Cq i).toQ : ℝ) - ((L3409Lo i).toQ : ℝ) ≤ ((L3409Wq i).toQ : ℝ) := by
  intro i
  have h : (L3409Cq i).toQ - (L3409Lo i).toQ ≤ (L3409Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3409Hwhi : ∀ i, ((L3409Hi i).toQ : ℝ) - ((L3409Cq i).toQ : ℝ) ≤ ((L3409Wq i).toQ : ℝ) := by
  intro i
  have h : (L3409Hi i).toQ - (L3409Cq i).toQ ≤ (L3409Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3409Ctx : NLCtx L3409Cert :=
  mkCtx L3409Cert L3409Hlo L3409Hhi L3409Hwlo L3409Hwhi

/-- **The packed terminal accepts `L3409`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3409Term : pCheckTerm L3409W L3409Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3409TermPos : ∀ x ∈ L3409Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3409Ctx) L3409W_le L3409W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3409Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3409Shape pshapes_len)
    L3409Shape hpos hfoldPS L3409Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3409Bank {x : Fin 6 → ℝ} (hx : x ∈ L3409Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3409TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3410 -/

def L3410Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3410Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3410Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3410Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3410Cert : NLICert6 := mkRad2Cert L3410Lo L3410Hi L3410Cq L3410Wq

def L3410W : Fin 6 → PInt := rad2W L3410Cert

theorem L3410W_le : ∀ i, (L3410Cert.wq i).toQ ≤ (L3410W i).toQ := rad2W_le _

theorem L3410W_nonneg : ∀ i, 0 ≤ (L3410Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3410Wq i).toQ := by fin_cases i <;> norm_num [L3410Wq, QR.toQ]
  exact h

theorem L3410Shape : L3410Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3410Hlo : ∀ i, ((L3410Lo i).toQ : ℝ) ≤ ((L3410Cq i).toQ : ℝ) := by
  intro i
  have h : (L3410Lo i).toQ ≤ (L3410Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3410Hhi : ∀ i, ((L3410Cq i).toQ : ℝ) ≤ ((L3410Hi i).toQ : ℝ) := by
  intro i
  have h : (L3410Cq i).toQ ≤ (L3410Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3410Hwlo : ∀ i, ((L3410Cq i).toQ : ℝ) - ((L3410Lo i).toQ : ℝ) ≤ ((L3410Wq i).toQ : ℝ) := by
  intro i
  have h : (L3410Cq i).toQ - (L3410Lo i).toQ ≤ (L3410Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3410Hwhi : ∀ i, ((L3410Hi i).toQ : ℝ) - ((L3410Cq i).toQ : ℝ) ≤ ((L3410Wq i).toQ : ℝ) := by
  intro i
  have h : (L3410Hi i).toQ - (L3410Cq i).toQ ≤ (L3410Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3410Ctx : NLCtx L3410Cert :=
  mkCtx L3410Cert L3410Hlo L3410Hhi L3410Hwlo L3410Hwhi

/-- **The packed terminal accepts `L3410`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3410Term : pCheckTerm L3410W L3410Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3410TermPos : ∀ x ∈ L3410Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3410Ctx) L3410W_le L3410W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3410Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3410Shape pshapes_len)
    L3410Shape hpos hfoldPS L3410Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3410Bank {x : Fin 6 → ℝ} (hx : x ∈ L3410Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3410TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3411 -/

def L3411Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3411Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3411Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3411Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3411Cert : NLICert6 := mkRad2Cert L3411Lo L3411Hi L3411Cq L3411Wq

def L3411W : Fin 6 → PInt := rad2W L3411Cert

theorem L3411W_le : ∀ i, (L3411Cert.wq i).toQ ≤ (L3411W i).toQ := rad2W_le _

theorem L3411W_nonneg : ∀ i, 0 ≤ (L3411Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3411Wq i).toQ := by fin_cases i <;> norm_num [L3411Wq, QR.toQ]
  exact h

theorem L3411Shape : L3411Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3411Hlo : ∀ i, ((L3411Lo i).toQ : ℝ) ≤ ((L3411Cq i).toQ : ℝ) := by
  intro i
  have h : (L3411Lo i).toQ ≤ (L3411Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3411Hhi : ∀ i, ((L3411Cq i).toQ : ℝ) ≤ ((L3411Hi i).toQ : ℝ) := by
  intro i
  have h : (L3411Cq i).toQ ≤ (L3411Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3411Hwlo : ∀ i, ((L3411Cq i).toQ : ℝ) - ((L3411Lo i).toQ : ℝ) ≤ ((L3411Wq i).toQ : ℝ) := by
  intro i
  have h : (L3411Cq i).toQ - (L3411Lo i).toQ ≤ (L3411Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3411Hwhi : ∀ i, ((L3411Hi i).toQ : ℝ) - ((L3411Cq i).toQ : ℝ) ≤ ((L3411Wq i).toQ : ℝ) := by
  intro i
  have h : (L3411Hi i).toQ - (L3411Cq i).toQ ≤ (L3411Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3411Ctx : NLCtx L3411Cert :=
  mkCtx L3411Cert L3411Hlo L3411Hhi L3411Hwlo L3411Hwhi

/-- **The packed terminal accepts `L3411`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3411Term : pCheckTerm L3411W L3411Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3411TermPos : ∀ x ∈ L3411Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3411Ctx) L3411W_le L3411W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3411Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3411Shape pshapes_len)
    L3411Shape hpos hfoldPS L3411Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3411Bank {x : Fin 6 → ℝ} (hx : x ∈ L3411Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3411TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3412 -/

def L3412Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3412Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3412Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3412Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3412Cert : NLICert6 := mkRad2Cert L3412Lo L3412Hi L3412Cq L3412Wq

def L3412W : Fin 6 → PInt := rad2W L3412Cert

theorem L3412W_le : ∀ i, (L3412Cert.wq i).toQ ≤ (L3412W i).toQ := rad2W_le _

theorem L3412W_nonneg : ∀ i, 0 ≤ (L3412Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3412Wq i).toQ := by fin_cases i <;> norm_num [L3412Wq, QR.toQ]
  exact h

theorem L3412Shape : L3412Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3412Hlo : ∀ i, ((L3412Lo i).toQ : ℝ) ≤ ((L3412Cq i).toQ : ℝ) := by
  intro i
  have h : (L3412Lo i).toQ ≤ (L3412Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3412Hhi : ∀ i, ((L3412Cq i).toQ : ℝ) ≤ ((L3412Hi i).toQ : ℝ) := by
  intro i
  have h : (L3412Cq i).toQ ≤ (L3412Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3412Hwlo : ∀ i, ((L3412Cq i).toQ : ℝ) - ((L3412Lo i).toQ : ℝ) ≤ ((L3412Wq i).toQ : ℝ) := by
  intro i
  have h : (L3412Cq i).toQ - (L3412Lo i).toQ ≤ (L3412Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3412Hwhi : ∀ i, ((L3412Hi i).toQ : ℝ) - ((L3412Cq i).toQ : ℝ) ≤ ((L3412Wq i).toQ : ℝ) := by
  intro i
  have h : (L3412Hi i).toQ - (L3412Cq i).toQ ≤ (L3412Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3412Ctx : NLCtx L3412Cert :=
  mkCtx L3412Cert L3412Hlo L3412Hhi L3412Hwlo L3412Hwhi

/-- **The packed terminal accepts `L3412`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3412Term : pCheckTerm L3412W L3412Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3412TermPos : ∀ x ∈ L3412Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3412Ctx) L3412W_le L3412W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3412Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3412Shape pshapes_len)
    L3412Shape hpos hfoldPS L3412Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3412Bank {x : Fin 6 → ℝ} (hx : x ∈ L3412Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3412TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3413 -/

def L3413Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3413Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3413Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3413Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3413Cert : NLICert6 := mkRad2Cert L3413Lo L3413Hi L3413Cq L3413Wq

def L3413W : Fin 6 → PInt := rad2W L3413Cert

theorem L3413W_le : ∀ i, (L3413Cert.wq i).toQ ≤ (L3413W i).toQ := rad2W_le _

theorem L3413W_nonneg : ∀ i, 0 ≤ (L3413Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3413Wq i).toQ := by fin_cases i <;> norm_num [L3413Wq, QR.toQ]
  exact h

theorem L3413Shape : L3413Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3413Hlo : ∀ i, ((L3413Lo i).toQ : ℝ) ≤ ((L3413Cq i).toQ : ℝ) := by
  intro i
  have h : (L3413Lo i).toQ ≤ (L3413Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3413Hhi : ∀ i, ((L3413Cq i).toQ : ℝ) ≤ ((L3413Hi i).toQ : ℝ) := by
  intro i
  have h : (L3413Cq i).toQ ≤ (L3413Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3413Hwlo : ∀ i, ((L3413Cq i).toQ : ℝ) - ((L3413Lo i).toQ : ℝ) ≤ ((L3413Wq i).toQ : ℝ) := by
  intro i
  have h : (L3413Cq i).toQ - (L3413Lo i).toQ ≤ (L3413Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3413Hwhi : ∀ i, ((L3413Hi i).toQ : ℝ) - ((L3413Cq i).toQ : ℝ) ≤ ((L3413Wq i).toQ : ℝ) := by
  intro i
  have h : (L3413Hi i).toQ - (L3413Cq i).toQ ≤ (L3413Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3413Ctx : NLCtx L3413Cert :=
  mkCtx L3413Cert L3413Hlo L3413Hhi L3413Hwlo L3413Hwhi

/-- **The packed terminal accepts `L3413`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3413Term : pCheckTerm L3413W L3413Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3413TermPos : ∀ x ∈ L3413Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3413Ctx) L3413W_le L3413W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3413Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3413Shape pshapes_len)
    L3413Shape hpos hfoldPS L3413Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3413Bank {x : Fin 6 → ℝ} (hx : x ∈ L3413Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3413TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3414 -/

def L3414Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3414Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3414Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3414Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3414Cert : NLICert6 := mkRad2Cert L3414Lo L3414Hi L3414Cq L3414Wq

def L3414W : Fin 6 → PInt := rad2W L3414Cert

theorem L3414W_le : ∀ i, (L3414Cert.wq i).toQ ≤ (L3414W i).toQ := rad2W_le _

theorem L3414W_nonneg : ∀ i, 0 ≤ (L3414Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3414Wq i).toQ := by fin_cases i <;> norm_num [L3414Wq, QR.toQ]
  exact h

theorem L3414Shape : L3414Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3414Hlo : ∀ i, ((L3414Lo i).toQ : ℝ) ≤ ((L3414Cq i).toQ : ℝ) := by
  intro i
  have h : (L3414Lo i).toQ ≤ (L3414Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3414Hhi : ∀ i, ((L3414Cq i).toQ : ℝ) ≤ ((L3414Hi i).toQ : ℝ) := by
  intro i
  have h : (L3414Cq i).toQ ≤ (L3414Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3414Hwlo : ∀ i, ((L3414Cq i).toQ : ℝ) - ((L3414Lo i).toQ : ℝ) ≤ ((L3414Wq i).toQ : ℝ) := by
  intro i
  have h : (L3414Cq i).toQ - (L3414Lo i).toQ ≤ (L3414Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3414Hwhi : ∀ i, ((L3414Hi i).toQ : ℝ) - ((L3414Cq i).toQ : ℝ) ≤ ((L3414Wq i).toQ : ℝ) := by
  intro i
  have h : (L3414Hi i).toQ - (L3414Cq i).toQ ≤ (L3414Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3414Ctx : NLCtx L3414Cert :=
  mkCtx L3414Cert L3414Hlo L3414Hhi L3414Hwlo L3414Hwhi

/-- **The packed terminal accepts `L3414`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3414Term : pCheckTerm L3414W L3414Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3414TermPos : ∀ x ∈ L3414Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3414Ctx) L3414W_le L3414W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3414Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3414Shape pshapes_len)
    L3414Shape hpos hfoldPS L3414Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3414Bank {x : Fin 6 → ℝ} (hx : x ∈ L3414Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3414TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3415 -/

def L3415Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3415Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3415Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3415Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3415Cert : NLICert6 := mkRad2Cert L3415Lo L3415Hi L3415Cq L3415Wq

def L3415W : Fin 6 → PInt := rad2W L3415Cert

theorem L3415W_le : ∀ i, (L3415Cert.wq i).toQ ≤ (L3415W i).toQ := rad2W_le _

theorem L3415W_nonneg : ∀ i, 0 ≤ (L3415Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3415Wq i).toQ := by fin_cases i <;> norm_num [L3415Wq, QR.toQ]
  exact h

theorem L3415Shape : L3415Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3415Hlo : ∀ i, ((L3415Lo i).toQ : ℝ) ≤ ((L3415Cq i).toQ : ℝ) := by
  intro i
  have h : (L3415Lo i).toQ ≤ (L3415Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3415Hhi : ∀ i, ((L3415Cq i).toQ : ℝ) ≤ ((L3415Hi i).toQ : ℝ) := by
  intro i
  have h : (L3415Cq i).toQ ≤ (L3415Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3415Hwlo : ∀ i, ((L3415Cq i).toQ : ℝ) - ((L3415Lo i).toQ : ℝ) ≤ ((L3415Wq i).toQ : ℝ) := by
  intro i
  have h : (L3415Cq i).toQ - (L3415Lo i).toQ ≤ (L3415Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3415Hwhi : ∀ i, ((L3415Hi i).toQ : ℝ) - ((L3415Cq i).toQ : ℝ) ≤ ((L3415Wq i).toQ : ℝ) := by
  intro i
  have h : (L3415Hi i).toQ - (L3415Cq i).toQ ≤ (L3415Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3415Ctx : NLCtx L3415Cert :=
  mkCtx L3415Cert L3415Hlo L3415Hhi L3415Hwlo L3415Hwhi

/-- **The packed terminal accepts `L3415`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3415Term : pCheckTerm L3415W L3415Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3415TermPos : ∀ x ∈ L3415Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3415Ctx) L3415W_le L3415W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3415Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3415Shape pshapes_len)
    L3415Shape hpos hfoldPS L3415Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3415Bank {x : Fin 6 → ℝ} (hx : x ∈ L3415Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3415TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3416 -/

def L3416Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3416Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3416Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3416Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3416Cert : NLICert6 := mkRad2Cert L3416Lo L3416Hi L3416Cq L3416Wq

def L3416W : Fin 6 → PInt := rad2W L3416Cert

theorem L3416W_le : ∀ i, (L3416Cert.wq i).toQ ≤ (L3416W i).toQ := rad2W_le _

theorem L3416W_nonneg : ∀ i, 0 ≤ (L3416Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3416Wq i).toQ := by fin_cases i <;> norm_num [L3416Wq, QR.toQ]
  exact h

theorem L3416Shape : L3416Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3416Hlo : ∀ i, ((L3416Lo i).toQ : ℝ) ≤ ((L3416Cq i).toQ : ℝ) := by
  intro i
  have h : (L3416Lo i).toQ ≤ (L3416Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3416Hhi : ∀ i, ((L3416Cq i).toQ : ℝ) ≤ ((L3416Hi i).toQ : ℝ) := by
  intro i
  have h : (L3416Cq i).toQ ≤ (L3416Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3416Hwlo : ∀ i, ((L3416Cq i).toQ : ℝ) - ((L3416Lo i).toQ : ℝ) ≤ ((L3416Wq i).toQ : ℝ) := by
  intro i
  have h : (L3416Cq i).toQ - (L3416Lo i).toQ ≤ (L3416Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3416Hwhi : ∀ i, ((L3416Hi i).toQ : ℝ) - ((L3416Cq i).toQ : ℝ) ≤ ((L3416Wq i).toQ : ℝ) := by
  intro i
  have h : (L3416Hi i).toQ - (L3416Cq i).toQ ≤ (L3416Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3416Ctx : NLCtx L3416Cert :=
  mkCtx L3416Cert L3416Hlo L3416Hhi L3416Hwlo L3416Hwhi

/-- **The packed terminal accepts `L3416`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3416Term : pCheckTerm L3416W L3416Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3416TermPos : ∀ x ∈ L3416Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3416Ctx) L3416W_le L3416W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3416Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3416Shape pshapes_len)
    L3416Shape hpos hfoldPS L3416Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3416Bank {x : Fin 6 → ℝ} (hx : x ∈ L3416Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3416TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3417 -/

def L3417Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3417Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3417Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3417Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3417Cert : NLICert6 := mkRad2Cert L3417Lo L3417Hi L3417Cq L3417Wq

def L3417W : Fin 6 → PInt := rad2W L3417Cert

theorem L3417W_le : ∀ i, (L3417Cert.wq i).toQ ≤ (L3417W i).toQ := rad2W_le _

theorem L3417W_nonneg : ∀ i, 0 ≤ (L3417Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3417Wq i).toQ := by fin_cases i <;> norm_num [L3417Wq, QR.toQ]
  exact h

theorem L3417Shape : L3417Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3417Hlo : ∀ i, ((L3417Lo i).toQ : ℝ) ≤ ((L3417Cq i).toQ : ℝ) := by
  intro i
  have h : (L3417Lo i).toQ ≤ (L3417Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3417Hhi : ∀ i, ((L3417Cq i).toQ : ℝ) ≤ ((L3417Hi i).toQ : ℝ) := by
  intro i
  have h : (L3417Cq i).toQ ≤ (L3417Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3417Hwlo : ∀ i, ((L3417Cq i).toQ : ℝ) - ((L3417Lo i).toQ : ℝ) ≤ ((L3417Wq i).toQ : ℝ) := by
  intro i
  have h : (L3417Cq i).toQ - (L3417Lo i).toQ ≤ (L3417Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3417Hwhi : ∀ i, ((L3417Hi i).toQ : ℝ) - ((L3417Cq i).toQ : ℝ) ≤ ((L3417Wq i).toQ : ℝ) := by
  intro i
  have h : (L3417Hi i).toQ - (L3417Cq i).toQ ≤ (L3417Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3417Ctx : NLCtx L3417Cert :=
  mkCtx L3417Cert L3417Hlo L3417Hhi L3417Hwlo L3417Hwhi

/-- **The packed terminal accepts `L3417`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3417Term : pCheckTerm L3417W L3417Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3417TermPos : ∀ x ∈ L3417Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3417Ctx) L3417W_le L3417W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3417Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3417Shape pshapes_len)
    L3417Shape hpos hfoldPS L3417Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3417Bank {x : Fin 6 → ℝ} (hx : x ∈ L3417Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3417TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3418 -/

def L3418Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3418Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3418Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3418Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3418Cert : NLICert6 := mkRad2Cert L3418Lo L3418Hi L3418Cq L3418Wq

def L3418W : Fin 6 → PInt := rad2W L3418Cert

theorem L3418W_le : ∀ i, (L3418Cert.wq i).toQ ≤ (L3418W i).toQ := rad2W_le _

theorem L3418W_nonneg : ∀ i, 0 ≤ (L3418Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3418Wq i).toQ := by fin_cases i <;> norm_num [L3418Wq, QR.toQ]
  exact h

theorem L3418Shape : L3418Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3418Hlo : ∀ i, ((L3418Lo i).toQ : ℝ) ≤ ((L3418Cq i).toQ : ℝ) := by
  intro i
  have h : (L3418Lo i).toQ ≤ (L3418Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3418Hhi : ∀ i, ((L3418Cq i).toQ : ℝ) ≤ ((L3418Hi i).toQ : ℝ) := by
  intro i
  have h : (L3418Cq i).toQ ≤ (L3418Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3418Hwlo : ∀ i, ((L3418Cq i).toQ : ℝ) - ((L3418Lo i).toQ : ℝ) ≤ ((L3418Wq i).toQ : ℝ) := by
  intro i
  have h : (L3418Cq i).toQ - (L3418Lo i).toQ ≤ (L3418Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3418Hwhi : ∀ i, ((L3418Hi i).toQ : ℝ) - ((L3418Cq i).toQ : ℝ) ≤ ((L3418Wq i).toQ : ℝ) := by
  intro i
  have h : (L3418Hi i).toQ - (L3418Cq i).toQ ≤ (L3418Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3418Ctx : NLCtx L3418Cert :=
  mkCtx L3418Cert L3418Hlo L3418Hhi L3418Hwlo L3418Hwhi

/-- **The packed terminal accepts `L3418`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3418Term : pCheckTerm L3418W L3418Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3418TermPos : ∀ x ∈ L3418Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3418Ctx) L3418W_le L3418W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3418Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3418Shape pshapes_len)
    L3418Shape hpos hfoldPS L3418Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3418Bank {x : Fin 6 → ℝ} (hx : x ∈ L3418Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3418TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3419 -/

def L3419Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3419Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3419Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3419Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3419Cert : NLICert6 := mkRad2Cert L3419Lo L3419Hi L3419Cq L3419Wq

def L3419W : Fin 6 → PInt := rad2W L3419Cert

theorem L3419W_le : ∀ i, (L3419Cert.wq i).toQ ≤ (L3419W i).toQ := rad2W_le _

theorem L3419W_nonneg : ∀ i, 0 ≤ (L3419Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3419Wq i).toQ := by fin_cases i <;> norm_num [L3419Wq, QR.toQ]
  exact h

theorem L3419Shape : L3419Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3419Hlo : ∀ i, ((L3419Lo i).toQ : ℝ) ≤ ((L3419Cq i).toQ : ℝ) := by
  intro i
  have h : (L3419Lo i).toQ ≤ (L3419Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3419Hhi : ∀ i, ((L3419Cq i).toQ : ℝ) ≤ ((L3419Hi i).toQ : ℝ) := by
  intro i
  have h : (L3419Cq i).toQ ≤ (L3419Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3419Hwlo : ∀ i, ((L3419Cq i).toQ : ℝ) - ((L3419Lo i).toQ : ℝ) ≤ ((L3419Wq i).toQ : ℝ) := by
  intro i
  have h : (L3419Cq i).toQ - (L3419Lo i).toQ ≤ (L3419Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3419Hwhi : ∀ i, ((L3419Hi i).toQ : ℝ) - ((L3419Cq i).toQ : ℝ) ≤ ((L3419Wq i).toQ : ℝ) := by
  intro i
  have h : (L3419Hi i).toQ - (L3419Cq i).toQ ≤ (L3419Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3419Ctx : NLCtx L3419Cert :=
  mkCtx L3419Cert L3419Hlo L3419Hhi L3419Hwlo L3419Hwhi

/-- **The packed terminal accepts `L3419`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3419Term : pCheckTerm L3419W L3419Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3419TermPos : ∀ x ∈ L3419Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3419Ctx) L3419W_le L3419W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3419Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3419Shape pshapes_len)
    L3419Shape hpos hfoldPS L3419Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3419Bank {x : Fin 6 → ℝ} (hx : x ∈ L3419Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3419TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3420 -/

def L3420Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3420Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3420Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3420Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3420Cert : NLICert6 := mkRad2Cert L3420Lo L3420Hi L3420Cq L3420Wq

def L3420W : Fin 6 → PInt := rad2W L3420Cert

theorem L3420W_le : ∀ i, (L3420Cert.wq i).toQ ≤ (L3420W i).toQ := rad2W_le _

theorem L3420W_nonneg : ∀ i, 0 ≤ (L3420Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3420Wq i).toQ := by fin_cases i <;> norm_num [L3420Wq, QR.toQ]
  exact h

theorem L3420Shape : L3420Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3420Hlo : ∀ i, ((L3420Lo i).toQ : ℝ) ≤ ((L3420Cq i).toQ : ℝ) := by
  intro i
  have h : (L3420Lo i).toQ ≤ (L3420Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3420Hhi : ∀ i, ((L3420Cq i).toQ : ℝ) ≤ ((L3420Hi i).toQ : ℝ) := by
  intro i
  have h : (L3420Cq i).toQ ≤ (L3420Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3420Hwlo : ∀ i, ((L3420Cq i).toQ : ℝ) - ((L3420Lo i).toQ : ℝ) ≤ ((L3420Wq i).toQ : ℝ) := by
  intro i
  have h : (L3420Cq i).toQ - (L3420Lo i).toQ ≤ (L3420Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3420Hwhi : ∀ i, ((L3420Hi i).toQ : ℝ) - ((L3420Cq i).toQ : ℝ) ≤ ((L3420Wq i).toQ : ℝ) := by
  intro i
  have h : (L3420Hi i).toQ - (L3420Cq i).toQ ≤ (L3420Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3420Ctx : NLCtx L3420Cert :=
  mkCtx L3420Cert L3420Hlo L3420Hhi L3420Hwlo L3420Hwhi

/-- **The packed terminal accepts `L3420`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3420Term : pCheckTerm L3420W L3420Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3420TermPos : ∀ x ∈ L3420Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3420Ctx) L3420W_le L3420W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3420Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3420Shape pshapes_len)
    L3420Shape hpos hfoldPS L3420Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3420Bank {x : Fin 6 → ℝ} (hx : x ∈ L3420Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3420TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3421 -/

def L3421Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3421Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3421Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3421Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3421Cert : NLICert6 := mkRad2Cert L3421Lo L3421Hi L3421Cq L3421Wq

def L3421W : Fin 6 → PInt := rad2W L3421Cert

theorem L3421W_le : ∀ i, (L3421Cert.wq i).toQ ≤ (L3421W i).toQ := rad2W_le _

theorem L3421W_nonneg : ∀ i, 0 ≤ (L3421Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3421Wq i).toQ := by fin_cases i <;> norm_num [L3421Wq, QR.toQ]
  exact h

theorem L3421Shape : L3421Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3421Hlo : ∀ i, ((L3421Lo i).toQ : ℝ) ≤ ((L3421Cq i).toQ : ℝ) := by
  intro i
  have h : (L3421Lo i).toQ ≤ (L3421Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3421Hhi : ∀ i, ((L3421Cq i).toQ : ℝ) ≤ ((L3421Hi i).toQ : ℝ) := by
  intro i
  have h : (L3421Cq i).toQ ≤ (L3421Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3421Hwlo : ∀ i, ((L3421Cq i).toQ : ℝ) - ((L3421Lo i).toQ : ℝ) ≤ ((L3421Wq i).toQ : ℝ) := by
  intro i
  have h : (L3421Cq i).toQ - (L3421Lo i).toQ ≤ (L3421Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3421Hwhi : ∀ i, ((L3421Hi i).toQ : ℝ) - ((L3421Cq i).toQ : ℝ) ≤ ((L3421Wq i).toQ : ℝ) := by
  intro i
  have h : (L3421Hi i).toQ - (L3421Cq i).toQ ≤ (L3421Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3421Ctx : NLCtx L3421Cert :=
  mkCtx L3421Cert L3421Hlo L3421Hhi L3421Hwlo L3421Hwhi

/-- **The packed terminal accepts `L3421`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3421Term : pCheckTerm L3421W L3421Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3421TermPos : ∀ x ∈ L3421Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3421Ctx) L3421W_le L3421W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3421Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3421Shape pshapes_len)
    L3421Shape hpos hfoldPS L3421Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3421Bank {x : Fin 6 → ℝ} (hx : x ∈ L3421Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3421TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3422 -/

def L3422Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3422Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3422Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3422Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3422Cert : NLICert6 := mkRad2Cert L3422Lo L3422Hi L3422Cq L3422Wq

def L3422W : Fin 6 → PInt := rad2W L3422Cert

theorem L3422W_le : ∀ i, (L3422Cert.wq i).toQ ≤ (L3422W i).toQ := rad2W_le _

theorem L3422W_nonneg : ∀ i, 0 ≤ (L3422Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3422Wq i).toQ := by fin_cases i <;> norm_num [L3422Wq, QR.toQ]
  exact h

theorem L3422Shape : L3422Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3422Hlo : ∀ i, ((L3422Lo i).toQ : ℝ) ≤ ((L3422Cq i).toQ : ℝ) := by
  intro i
  have h : (L3422Lo i).toQ ≤ (L3422Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3422Hhi : ∀ i, ((L3422Cq i).toQ : ℝ) ≤ ((L3422Hi i).toQ : ℝ) := by
  intro i
  have h : (L3422Cq i).toQ ≤ (L3422Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3422Hwlo : ∀ i, ((L3422Cq i).toQ : ℝ) - ((L3422Lo i).toQ : ℝ) ≤ ((L3422Wq i).toQ : ℝ) := by
  intro i
  have h : (L3422Cq i).toQ - (L3422Lo i).toQ ≤ (L3422Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3422Hwhi : ∀ i, ((L3422Hi i).toQ : ℝ) - ((L3422Cq i).toQ : ℝ) ≤ ((L3422Wq i).toQ : ℝ) := by
  intro i
  have h : (L3422Hi i).toQ - (L3422Cq i).toQ ≤ (L3422Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3422Ctx : NLCtx L3422Cert :=
  mkCtx L3422Cert L3422Hlo L3422Hhi L3422Hwlo L3422Hwhi

/-- **The packed terminal accepts `L3422`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3422Term : pCheckTerm L3422W L3422Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3422TermPos : ∀ x ∈ L3422Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3422Ctx) L3422W_le L3422W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3422Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3422Shape pshapes_len)
    L3422Shape hpos hfoldPS L3422Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3422Bank {x : Fin 6 → ℝ} (hx : x ∈ L3422Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3422TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3423 -/

def L3423Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3423Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3423Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3423Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3423Cert : NLICert6 := mkRad2Cert L3423Lo L3423Hi L3423Cq L3423Wq

def L3423W : Fin 6 → PInt := rad2W L3423Cert

theorem L3423W_le : ∀ i, (L3423Cert.wq i).toQ ≤ (L3423W i).toQ := rad2W_le _

theorem L3423W_nonneg : ∀ i, 0 ≤ (L3423Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3423Wq i).toQ := by fin_cases i <;> norm_num [L3423Wq, QR.toQ]
  exact h

theorem L3423Shape : L3423Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3423Hlo : ∀ i, ((L3423Lo i).toQ : ℝ) ≤ ((L3423Cq i).toQ : ℝ) := by
  intro i
  have h : (L3423Lo i).toQ ≤ (L3423Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3423Hhi : ∀ i, ((L3423Cq i).toQ : ℝ) ≤ ((L3423Hi i).toQ : ℝ) := by
  intro i
  have h : (L3423Cq i).toQ ≤ (L3423Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3423Hwlo : ∀ i, ((L3423Cq i).toQ : ℝ) - ((L3423Lo i).toQ : ℝ) ≤ ((L3423Wq i).toQ : ℝ) := by
  intro i
  have h : (L3423Cq i).toQ - (L3423Lo i).toQ ≤ (L3423Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3423Hwhi : ∀ i, ((L3423Hi i).toQ : ℝ) - ((L3423Cq i).toQ : ℝ) ≤ ((L3423Wq i).toQ : ℝ) := by
  intro i
  have h : (L3423Hi i).toQ - (L3423Cq i).toQ ≤ (L3423Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3423Ctx : NLCtx L3423Cert :=
  mkCtx L3423Cert L3423Hlo L3423Hhi L3423Hwlo L3423Hwhi

/-- **The packed terminal accepts `L3423`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3423Term : pCheckTerm L3423W L3423Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3423TermPos : ∀ x ∈ L3423Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3423Ctx) L3423W_le L3423W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3423Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3423Shape pshapes_len)
    L3423Shape hpos hfoldPS L3423Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3423Bank {x : Fin 6 → ℝ} (hx : x ∈ L3423Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3423TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
