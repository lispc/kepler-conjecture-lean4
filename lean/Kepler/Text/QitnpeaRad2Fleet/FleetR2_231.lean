/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_231 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3696 -/

def L3696Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3696Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3696Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3696Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3696Cert : NLICert6 := mkRad2Cert L3696Lo L3696Hi L3696Cq L3696Wq

def L3696W : Fin 6 → PInt := rad2W L3696Cert

theorem L3696W_le : ∀ i, (L3696Cert.wq i).toQ ≤ (L3696W i).toQ := rad2W_le _

theorem L3696W_nonneg : ∀ i, 0 ≤ (L3696Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3696Wq i).toQ := by fin_cases i <;> norm_num [L3696Wq, QR.toQ]
  exact h

theorem L3696Shape : L3696Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3696Hlo : ∀ i, ((L3696Lo i).toQ : ℝ) ≤ ((L3696Cq i).toQ : ℝ) := by
  intro i
  have h : (L3696Lo i).toQ ≤ (L3696Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3696Hhi : ∀ i, ((L3696Cq i).toQ : ℝ) ≤ ((L3696Hi i).toQ : ℝ) := by
  intro i
  have h : (L3696Cq i).toQ ≤ (L3696Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3696Hwlo : ∀ i, ((L3696Cq i).toQ : ℝ) - ((L3696Lo i).toQ : ℝ) ≤ ((L3696Wq i).toQ : ℝ) := by
  intro i
  have h : (L3696Cq i).toQ - (L3696Lo i).toQ ≤ (L3696Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3696Hwhi : ∀ i, ((L3696Hi i).toQ : ℝ) - ((L3696Cq i).toQ : ℝ) ≤ ((L3696Wq i).toQ : ℝ) := by
  intro i
  have h : (L3696Hi i).toQ - (L3696Cq i).toQ ≤ (L3696Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3696Ctx : NLCtx L3696Cert :=
  mkCtx L3696Cert L3696Hlo L3696Hhi L3696Hwlo L3696Hwhi

/-- **The packed terminal accepts `L3696`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3696Term : pCheckTerm L3696W L3696Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3696TermPos : ∀ x ∈ L3696Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3696Ctx) L3696W_le L3696W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3696Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3696Shape pshapes_len)
    L3696Shape hpos hfoldPS L3696Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3696Bank {x : Fin 6 → ℝ} (hx : x ∈ L3696Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3696TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3697 -/

def L3697Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3697Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3697Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3697Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3697Cert : NLICert6 := mkRad2Cert L3697Lo L3697Hi L3697Cq L3697Wq

def L3697W : Fin 6 → PInt := rad2W L3697Cert

theorem L3697W_le : ∀ i, (L3697Cert.wq i).toQ ≤ (L3697W i).toQ := rad2W_le _

theorem L3697W_nonneg : ∀ i, 0 ≤ (L3697Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3697Wq i).toQ := by fin_cases i <;> norm_num [L3697Wq, QR.toQ]
  exact h

theorem L3697Shape : L3697Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3697Hlo : ∀ i, ((L3697Lo i).toQ : ℝ) ≤ ((L3697Cq i).toQ : ℝ) := by
  intro i
  have h : (L3697Lo i).toQ ≤ (L3697Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3697Hhi : ∀ i, ((L3697Cq i).toQ : ℝ) ≤ ((L3697Hi i).toQ : ℝ) := by
  intro i
  have h : (L3697Cq i).toQ ≤ (L3697Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3697Hwlo : ∀ i, ((L3697Cq i).toQ : ℝ) - ((L3697Lo i).toQ : ℝ) ≤ ((L3697Wq i).toQ : ℝ) := by
  intro i
  have h : (L3697Cq i).toQ - (L3697Lo i).toQ ≤ (L3697Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3697Hwhi : ∀ i, ((L3697Hi i).toQ : ℝ) - ((L3697Cq i).toQ : ℝ) ≤ ((L3697Wq i).toQ : ℝ) := by
  intro i
  have h : (L3697Hi i).toQ - (L3697Cq i).toQ ≤ (L3697Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3697Ctx : NLCtx L3697Cert :=
  mkCtx L3697Cert L3697Hlo L3697Hhi L3697Hwlo L3697Hwhi

/-- **The packed terminal accepts `L3697`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3697Term : pCheckTerm L3697W L3697Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3697TermPos : ∀ x ∈ L3697Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3697Ctx) L3697W_le L3697W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3697Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3697Shape pshapes_len)
    L3697Shape hpos hfoldPS L3697Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3697Bank {x : Fin 6 → ℝ} (hx : x ∈ L3697Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3697TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3698 -/

def L3698Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3698Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3698Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3698Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3698Cert : NLICert6 := mkRad2Cert L3698Lo L3698Hi L3698Cq L3698Wq

def L3698W : Fin 6 → PInt := rad2W L3698Cert

theorem L3698W_le : ∀ i, (L3698Cert.wq i).toQ ≤ (L3698W i).toQ := rad2W_le _

theorem L3698W_nonneg : ∀ i, 0 ≤ (L3698Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3698Wq i).toQ := by fin_cases i <;> norm_num [L3698Wq, QR.toQ]
  exact h

theorem L3698Shape : L3698Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3698Hlo : ∀ i, ((L3698Lo i).toQ : ℝ) ≤ ((L3698Cq i).toQ : ℝ) := by
  intro i
  have h : (L3698Lo i).toQ ≤ (L3698Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3698Hhi : ∀ i, ((L3698Cq i).toQ : ℝ) ≤ ((L3698Hi i).toQ : ℝ) := by
  intro i
  have h : (L3698Cq i).toQ ≤ (L3698Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3698Hwlo : ∀ i, ((L3698Cq i).toQ : ℝ) - ((L3698Lo i).toQ : ℝ) ≤ ((L3698Wq i).toQ : ℝ) := by
  intro i
  have h : (L3698Cq i).toQ - (L3698Lo i).toQ ≤ (L3698Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3698Hwhi : ∀ i, ((L3698Hi i).toQ : ℝ) - ((L3698Cq i).toQ : ℝ) ≤ ((L3698Wq i).toQ : ℝ) := by
  intro i
  have h : (L3698Hi i).toQ - (L3698Cq i).toQ ≤ (L3698Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3698Ctx : NLCtx L3698Cert :=
  mkCtx L3698Cert L3698Hlo L3698Hhi L3698Hwlo L3698Hwhi

/-- **The packed terminal accepts `L3698`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3698Term : pCheckTerm L3698W L3698Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3698TermPos : ∀ x ∈ L3698Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3698Ctx) L3698W_le L3698W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3698Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3698Shape pshapes_len)
    L3698Shape hpos hfoldPS L3698Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3698Bank {x : Fin 6 → ℝ} (hx : x ∈ L3698Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3698TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3699 -/

def L3699Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3699Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3699Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3699Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3699Cert : NLICert6 := mkRad2Cert L3699Lo L3699Hi L3699Cq L3699Wq

def L3699W : Fin 6 → PInt := rad2W L3699Cert

theorem L3699W_le : ∀ i, (L3699Cert.wq i).toQ ≤ (L3699W i).toQ := rad2W_le _

theorem L3699W_nonneg : ∀ i, 0 ≤ (L3699Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3699Wq i).toQ := by fin_cases i <;> norm_num [L3699Wq, QR.toQ]
  exact h

theorem L3699Shape : L3699Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3699Hlo : ∀ i, ((L3699Lo i).toQ : ℝ) ≤ ((L3699Cq i).toQ : ℝ) := by
  intro i
  have h : (L3699Lo i).toQ ≤ (L3699Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3699Hhi : ∀ i, ((L3699Cq i).toQ : ℝ) ≤ ((L3699Hi i).toQ : ℝ) := by
  intro i
  have h : (L3699Cq i).toQ ≤ (L3699Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3699Hwlo : ∀ i, ((L3699Cq i).toQ : ℝ) - ((L3699Lo i).toQ : ℝ) ≤ ((L3699Wq i).toQ : ℝ) := by
  intro i
  have h : (L3699Cq i).toQ - (L3699Lo i).toQ ≤ (L3699Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3699Hwhi : ∀ i, ((L3699Hi i).toQ : ℝ) - ((L3699Cq i).toQ : ℝ) ≤ ((L3699Wq i).toQ : ℝ) := by
  intro i
  have h : (L3699Hi i).toQ - (L3699Cq i).toQ ≤ (L3699Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3699Ctx : NLCtx L3699Cert :=
  mkCtx L3699Cert L3699Hlo L3699Hhi L3699Hwlo L3699Hwhi

/-- **The packed terminal accepts `L3699`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3699Term : pCheckTerm L3699W L3699Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3699TermPos : ∀ x ∈ L3699Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3699Ctx) L3699W_le L3699W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3699Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3699Shape pshapes_len)
    L3699Shape hpos hfoldPS L3699Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3699Bank {x : Fin 6 → ℝ} (hx : x ∈ L3699Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3699TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3700 -/

def L3700Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3700Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3700Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3700Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3700Cert : NLICert6 := mkRad2Cert L3700Lo L3700Hi L3700Cq L3700Wq

def L3700W : Fin 6 → PInt := rad2W L3700Cert

theorem L3700W_le : ∀ i, (L3700Cert.wq i).toQ ≤ (L3700W i).toQ := rad2W_le _

theorem L3700W_nonneg : ∀ i, 0 ≤ (L3700Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3700Wq i).toQ := by fin_cases i <;> norm_num [L3700Wq, QR.toQ]
  exact h

theorem L3700Shape : L3700Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3700Hlo : ∀ i, ((L3700Lo i).toQ : ℝ) ≤ ((L3700Cq i).toQ : ℝ) := by
  intro i
  have h : (L3700Lo i).toQ ≤ (L3700Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3700Hhi : ∀ i, ((L3700Cq i).toQ : ℝ) ≤ ((L3700Hi i).toQ : ℝ) := by
  intro i
  have h : (L3700Cq i).toQ ≤ (L3700Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3700Hwlo : ∀ i, ((L3700Cq i).toQ : ℝ) - ((L3700Lo i).toQ : ℝ) ≤ ((L3700Wq i).toQ : ℝ) := by
  intro i
  have h : (L3700Cq i).toQ - (L3700Lo i).toQ ≤ (L3700Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3700Hwhi : ∀ i, ((L3700Hi i).toQ : ℝ) - ((L3700Cq i).toQ : ℝ) ≤ ((L3700Wq i).toQ : ℝ) := by
  intro i
  have h : (L3700Hi i).toQ - (L3700Cq i).toQ ≤ (L3700Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3700Ctx : NLCtx L3700Cert :=
  mkCtx L3700Cert L3700Hlo L3700Hhi L3700Hwlo L3700Hwhi

/-- **The packed terminal accepts `L3700`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3700Term : pCheckTerm L3700W L3700Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3700TermPos : ∀ x ∈ L3700Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3700Ctx) L3700W_le L3700W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3700Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3700Shape pshapes_len)
    L3700Shape hpos hfoldPS L3700Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3700Bank {x : Fin 6 → ℝ} (hx : x ∈ L3700Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3700TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3701 -/

def L3701Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3701Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3701Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3701Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3701Cert : NLICert6 := mkRad2Cert L3701Lo L3701Hi L3701Cq L3701Wq

def L3701W : Fin 6 → PInt := rad2W L3701Cert

theorem L3701W_le : ∀ i, (L3701Cert.wq i).toQ ≤ (L3701W i).toQ := rad2W_le _

theorem L3701W_nonneg : ∀ i, 0 ≤ (L3701Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3701Wq i).toQ := by fin_cases i <;> norm_num [L3701Wq, QR.toQ]
  exact h

theorem L3701Shape : L3701Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3701Hlo : ∀ i, ((L3701Lo i).toQ : ℝ) ≤ ((L3701Cq i).toQ : ℝ) := by
  intro i
  have h : (L3701Lo i).toQ ≤ (L3701Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3701Hhi : ∀ i, ((L3701Cq i).toQ : ℝ) ≤ ((L3701Hi i).toQ : ℝ) := by
  intro i
  have h : (L3701Cq i).toQ ≤ (L3701Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3701Hwlo : ∀ i, ((L3701Cq i).toQ : ℝ) - ((L3701Lo i).toQ : ℝ) ≤ ((L3701Wq i).toQ : ℝ) := by
  intro i
  have h : (L3701Cq i).toQ - (L3701Lo i).toQ ≤ (L3701Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3701Hwhi : ∀ i, ((L3701Hi i).toQ : ℝ) - ((L3701Cq i).toQ : ℝ) ≤ ((L3701Wq i).toQ : ℝ) := by
  intro i
  have h : (L3701Hi i).toQ - (L3701Cq i).toQ ≤ (L3701Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3701Ctx : NLCtx L3701Cert :=
  mkCtx L3701Cert L3701Hlo L3701Hhi L3701Hwlo L3701Hwhi

/-- **The packed terminal accepts `L3701`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3701Term : pCheckTerm L3701W L3701Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3701TermPos : ∀ x ∈ L3701Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3701Ctx) L3701W_le L3701W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3701Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3701Shape pshapes_len)
    L3701Shape hpos hfoldPS L3701Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3701Bank {x : Fin 6 → ℝ} (hx : x ∈ L3701Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3701TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3702 -/

def L3702Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3702Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3702Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3702Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3702Cert : NLICert6 := mkRad2Cert L3702Lo L3702Hi L3702Cq L3702Wq

def L3702W : Fin 6 → PInt := rad2W L3702Cert

theorem L3702W_le : ∀ i, (L3702Cert.wq i).toQ ≤ (L3702W i).toQ := rad2W_le _

theorem L3702W_nonneg : ∀ i, 0 ≤ (L3702Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3702Wq i).toQ := by fin_cases i <;> norm_num [L3702Wq, QR.toQ]
  exact h

theorem L3702Shape : L3702Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3702Hlo : ∀ i, ((L3702Lo i).toQ : ℝ) ≤ ((L3702Cq i).toQ : ℝ) := by
  intro i
  have h : (L3702Lo i).toQ ≤ (L3702Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3702Hhi : ∀ i, ((L3702Cq i).toQ : ℝ) ≤ ((L3702Hi i).toQ : ℝ) := by
  intro i
  have h : (L3702Cq i).toQ ≤ (L3702Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3702Hwlo : ∀ i, ((L3702Cq i).toQ : ℝ) - ((L3702Lo i).toQ : ℝ) ≤ ((L3702Wq i).toQ : ℝ) := by
  intro i
  have h : (L3702Cq i).toQ - (L3702Lo i).toQ ≤ (L3702Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3702Hwhi : ∀ i, ((L3702Hi i).toQ : ℝ) - ((L3702Cq i).toQ : ℝ) ≤ ((L3702Wq i).toQ : ℝ) := by
  intro i
  have h : (L3702Hi i).toQ - (L3702Cq i).toQ ≤ (L3702Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3702Ctx : NLCtx L3702Cert :=
  mkCtx L3702Cert L3702Hlo L3702Hhi L3702Hwlo L3702Hwhi

/-- **The packed terminal accepts `L3702`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3702Term : pCheckTerm L3702W L3702Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3702TermPos : ∀ x ∈ L3702Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3702Ctx) L3702W_le L3702W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3702Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3702Shape pshapes_len)
    L3702Shape hpos hfoldPS L3702Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3702Bank {x : Fin 6 → ℝ} (hx : x ∈ L3702Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3702TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3703 -/

def L3703Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3703Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3703Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3703Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3703Cert : NLICert6 := mkRad2Cert L3703Lo L3703Hi L3703Cq L3703Wq

def L3703W : Fin 6 → PInt := rad2W L3703Cert

theorem L3703W_le : ∀ i, (L3703Cert.wq i).toQ ≤ (L3703W i).toQ := rad2W_le _

theorem L3703W_nonneg : ∀ i, 0 ≤ (L3703Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3703Wq i).toQ := by fin_cases i <;> norm_num [L3703Wq, QR.toQ]
  exact h

theorem L3703Shape : L3703Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3703Hlo : ∀ i, ((L3703Lo i).toQ : ℝ) ≤ ((L3703Cq i).toQ : ℝ) := by
  intro i
  have h : (L3703Lo i).toQ ≤ (L3703Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3703Hhi : ∀ i, ((L3703Cq i).toQ : ℝ) ≤ ((L3703Hi i).toQ : ℝ) := by
  intro i
  have h : (L3703Cq i).toQ ≤ (L3703Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3703Hwlo : ∀ i, ((L3703Cq i).toQ : ℝ) - ((L3703Lo i).toQ : ℝ) ≤ ((L3703Wq i).toQ : ℝ) := by
  intro i
  have h : (L3703Cq i).toQ - (L3703Lo i).toQ ≤ (L3703Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3703Hwhi : ∀ i, ((L3703Hi i).toQ : ℝ) - ((L3703Cq i).toQ : ℝ) ≤ ((L3703Wq i).toQ : ℝ) := by
  intro i
  have h : (L3703Hi i).toQ - (L3703Cq i).toQ ≤ (L3703Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3703Ctx : NLCtx L3703Cert :=
  mkCtx L3703Cert L3703Hlo L3703Hhi L3703Hwlo L3703Hwhi

/-- **The packed terminal accepts `L3703`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3703Term : pCheckTerm L3703W L3703Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3703TermPos : ∀ x ∈ L3703Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3703Ctx) L3703W_le L3703W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3703Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3703Shape pshapes_len)
    L3703Shape hpos hfoldPS L3703Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3703Bank {x : Fin 6 → ℝ} (hx : x ∈ L3703Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3703TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3704 -/

def L3704Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3704Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3704Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3704Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3704Cert : NLICert6 := mkRad2Cert L3704Lo L3704Hi L3704Cq L3704Wq

def L3704W : Fin 6 → PInt := rad2W L3704Cert

theorem L3704W_le : ∀ i, (L3704Cert.wq i).toQ ≤ (L3704W i).toQ := rad2W_le _

theorem L3704W_nonneg : ∀ i, 0 ≤ (L3704Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3704Wq i).toQ := by fin_cases i <;> norm_num [L3704Wq, QR.toQ]
  exact h

theorem L3704Shape : L3704Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3704Hlo : ∀ i, ((L3704Lo i).toQ : ℝ) ≤ ((L3704Cq i).toQ : ℝ) := by
  intro i
  have h : (L3704Lo i).toQ ≤ (L3704Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3704Hhi : ∀ i, ((L3704Cq i).toQ : ℝ) ≤ ((L3704Hi i).toQ : ℝ) := by
  intro i
  have h : (L3704Cq i).toQ ≤ (L3704Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3704Hwlo : ∀ i, ((L3704Cq i).toQ : ℝ) - ((L3704Lo i).toQ : ℝ) ≤ ((L3704Wq i).toQ : ℝ) := by
  intro i
  have h : (L3704Cq i).toQ - (L3704Lo i).toQ ≤ (L3704Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3704Hwhi : ∀ i, ((L3704Hi i).toQ : ℝ) - ((L3704Cq i).toQ : ℝ) ≤ ((L3704Wq i).toQ : ℝ) := by
  intro i
  have h : (L3704Hi i).toQ - (L3704Cq i).toQ ≤ (L3704Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3704Ctx : NLCtx L3704Cert :=
  mkCtx L3704Cert L3704Hlo L3704Hhi L3704Hwlo L3704Hwhi

/-- **The packed terminal accepts `L3704`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3704Term : pCheckTerm L3704W L3704Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3704TermPos : ∀ x ∈ L3704Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3704Ctx) L3704W_le L3704W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3704Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3704Shape pshapes_len)
    L3704Shape hpos hfoldPS L3704Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3704Bank {x : Fin 6 → ℝ} (hx : x ∈ L3704Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3704TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3705 -/

def L3705Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3705Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3705Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3705Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3705Cert : NLICert6 := mkRad2Cert L3705Lo L3705Hi L3705Cq L3705Wq

def L3705W : Fin 6 → PInt := rad2W L3705Cert

theorem L3705W_le : ∀ i, (L3705Cert.wq i).toQ ≤ (L3705W i).toQ := rad2W_le _

theorem L3705W_nonneg : ∀ i, 0 ≤ (L3705Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3705Wq i).toQ := by fin_cases i <;> norm_num [L3705Wq, QR.toQ]
  exact h

theorem L3705Shape : L3705Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3705Hlo : ∀ i, ((L3705Lo i).toQ : ℝ) ≤ ((L3705Cq i).toQ : ℝ) := by
  intro i
  have h : (L3705Lo i).toQ ≤ (L3705Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3705Hhi : ∀ i, ((L3705Cq i).toQ : ℝ) ≤ ((L3705Hi i).toQ : ℝ) := by
  intro i
  have h : (L3705Cq i).toQ ≤ (L3705Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3705Hwlo : ∀ i, ((L3705Cq i).toQ : ℝ) - ((L3705Lo i).toQ : ℝ) ≤ ((L3705Wq i).toQ : ℝ) := by
  intro i
  have h : (L3705Cq i).toQ - (L3705Lo i).toQ ≤ (L3705Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3705Hwhi : ∀ i, ((L3705Hi i).toQ : ℝ) - ((L3705Cq i).toQ : ℝ) ≤ ((L3705Wq i).toQ : ℝ) := by
  intro i
  have h : (L3705Hi i).toQ - (L3705Cq i).toQ ≤ (L3705Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3705Ctx : NLCtx L3705Cert :=
  mkCtx L3705Cert L3705Hlo L3705Hhi L3705Hwlo L3705Hwhi

/-- **The packed terminal accepts `L3705`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3705Term : pCheckTerm L3705W L3705Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3705TermPos : ∀ x ∈ L3705Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3705Ctx) L3705W_le L3705W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3705Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3705Shape pshapes_len)
    L3705Shape hpos hfoldPS L3705Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3705Bank {x : Fin 6 → ℝ} (hx : x ∈ L3705Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3705TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3706 -/

def L3706Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3706Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3706Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3706Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3706Cert : NLICert6 := mkRad2Cert L3706Lo L3706Hi L3706Cq L3706Wq

def L3706W : Fin 6 → PInt := rad2W L3706Cert

theorem L3706W_le : ∀ i, (L3706Cert.wq i).toQ ≤ (L3706W i).toQ := rad2W_le _

theorem L3706W_nonneg : ∀ i, 0 ≤ (L3706Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3706Wq i).toQ := by fin_cases i <;> norm_num [L3706Wq, QR.toQ]
  exact h

theorem L3706Shape : L3706Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3706Hlo : ∀ i, ((L3706Lo i).toQ : ℝ) ≤ ((L3706Cq i).toQ : ℝ) := by
  intro i
  have h : (L3706Lo i).toQ ≤ (L3706Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3706Hhi : ∀ i, ((L3706Cq i).toQ : ℝ) ≤ ((L3706Hi i).toQ : ℝ) := by
  intro i
  have h : (L3706Cq i).toQ ≤ (L3706Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3706Hwlo : ∀ i, ((L3706Cq i).toQ : ℝ) - ((L3706Lo i).toQ : ℝ) ≤ ((L3706Wq i).toQ : ℝ) := by
  intro i
  have h : (L3706Cq i).toQ - (L3706Lo i).toQ ≤ (L3706Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3706Hwhi : ∀ i, ((L3706Hi i).toQ : ℝ) - ((L3706Cq i).toQ : ℝ) ≤ ((L3706Wq i).toQ : ℝ) := by
  intro i
  have h : (L3706Hi i).toQ - (L3706Cq i).toQ ≤ (L3706Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3706Ctx : NLCtx L3706Cert :=
  mkCtx L3706Cert L3706Hlo L3706Hhi L3706Hwlo L3706Hwhi

/-- **The packed terminal accepts `L3706`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3706Term : pCheckTerm L3706W L3706Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3706TermPos : ∀ x ∈ L3706Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3706Ctx) L3706W_le L3706W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3706Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3706Shape pshapes_len)
    L3706Shape hpos hfoldPS L3706Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3706Bank {x : Fin 6 → ℝ} (hx : x ∈ L3706Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3706TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3707 -/

def L3707Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3707Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3707Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3707Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3707Cert : NLICert6 := mkRad2Cert L3707Lo L3707Hi L3707Cq L3707Wq

def L3707W : Fin 6 → PInt := rad2W L3707Cert

theorem L3707W_le : ∀ i, (L3707Cert.wq i).toQ ≤ (L3707W i).toQ := rad2W_le _

theorem L3707W_nonneg : ∀ i, 0 ≤ (L3707Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3707Wq i).toQ := by fin_cases i <;> norm_num [L3707Wq, QR.toQ]
  exact h

theorem L3707Shape : L3707Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3707Hlo : ∀ i, ((L3707Lo i).toQ : ℝ) ≤ ((L3707Cq i).toQ : ℝ) := by
  intro i
  have h : (L3707Lo i).toQ ≤ (L3707Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3707Hhi : ∀ i, ((L3707Cq i).toQ : ℝ) ≤ ((L3707Hi i).toQ : ℝ) := by
  intro i
  have h : (L3707Cq i).toQ ≤ (L3707Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3707Hwlo : ∀ i, ((L3707Cq i).toQ : ℝ) - ((L3707Lo i).toQ : ℝ) ≤ ((L3707Wq i).toQ : ℝ) := by
  intro i
  have h : (L3707Cq i).toQ - (L3707Lo i).toQ ≤ (L3707Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3707Hwhi : ∀ i, ((L3707Hi i).toQ : ℝ) - ((L3707Cq i).toQ : ℝ) ≤ ((L3707Wq i).toQ : ℝ) := by
  intro i
  have h : (L3707Hi i).toQ - (L3707Cq i).toQ ≤ (L3707Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3707Ctx : NLCtx L3707Cert :=
  mkCtx L3707Cert L3707Hlo L3707Hhi L3707Hwlo L3707Hwhi

/-- **The packed terminal accepts `L3707`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3707Term : pCheckTerm L3707W L3707Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3707TermPos : ∀ x ∈ L3707Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3707Ctx) L3707W_le L3707W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3707Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3707Shape pshapes_len)
    L3707Shape hpos hfoldPS L3707Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3707Bank {x : Fin 6 → ℝ} (hx : x ∈ L3707Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3707TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3708 -/

def L3708Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3708Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3708Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3708Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3708Cert : NLICert6 := mkRad2Cert L3708Lo L3708Hi L3708Cq L3708Wq

def L3708W : Fin 6 → PInt := rad2W L3708Cert

theorem L3708W_le : ∀ i, (L3708Cert.wq i).toQ ≤ (L3708W i).toQ := rad2W_le _

theorem L3708W_nonneg : ∀ i, 0 ≤ (L3708Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3708Wq i).toQ := by fin_cases i <;> norm_num [L3708Wq, QR.toQ]
  exact h

theorem L3708Shape : L3708Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3708Hlo : ∀ i, ((L3708Lo i).toQ : ℝ) ≤ ((L3708Cq i).toQ : ℝ) := by
  intro i
  have h : (L3708Lo i).toQ ≤ (L3708Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3708Hhi : ∀ i, ((L3708Cq i).toQ : ℝ) ≤ ((L3708Hi i).toQ : ℝ) := by
  intro i
  have h : (L3708Cq i).toQ ≤ (L3708Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3708Hwlo : ∀ i, ((L3708Cq i).toQ : ℝ) - ((L3708Lo i).toQ : ℝ) ≤ ((L3708Wq i).toQ : ℝ) := by
  intro i
  have h : (L3708Cq i).toQ - (L3708Lo i).toQ ≤ (L3708Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3708Hwhi : ∀ i, ((L3708Hi i).toQ : ℝ) - ((L3708Cq i).toQ : ℝ) ≤ ((L3708Wq i).toQ : ℝ) := by
  intro i
  have h : (L3708Hi i).toQ - (L3708Cq i).toQ ≤ (L3708Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3708Ctx : NLCtx L3708Cert :=
  mkCtx L3708Cert L3708Hlo L3708Hhi L3708Hwlo L3708Hwhi

/-- **The packed terminal accepts `L3708`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3708Term : pCheckTerm L3708W L3708Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3708TermPos : ∀ x ∈ L3708Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3708Ctx) L3708W_le L3708W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3708Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3708Shape pshapes_len)
    L3708Shape hpos hfoldPS L3708Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3708Bank {x : Fin 6 → ℝ} (hx : x ∈ L3708Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3708TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3709 -/

def L3709Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3709Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3709Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3709Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3709Cert : NLICert6 := mkRad2Cert L3709Lo L3709Hi L3709Cq L3709Wq

def L3709W : Fin 6 → PInt := rad2W L3709Cert

theorem L3709W_le : ∀ i, (L3709Cert.wq i).toQ ≤ (L3709W i).toQ := rad2W_le _

theorem L3709W_nonneg : ∀ i, 0 ≤ (L3709Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3709Wq i).toQ := by fin_cases i <;> norm_num [L3709Wq, QR.toQ]
  exact h

theorem L3709Shape : L3709Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3709Hlo : ∀ i, ((L3709Lo i).toQ : ℝ) ≤ ((L3709Cq i).toQ : ℝ) := by
  intro i
  have h : (L3709Lo i).toQ ≤ (L3709Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3709Hhi : ∀ i, ((L3709Cq i).toQ : ℝ) ≤ ((L3709Hi i).toQ : ℝ) := by
  intro i
  have h : (L3709Cq i).toQ ≤ (L3709Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3709Hwlo : ∀ i, ((L3709Cq i).toQ : ℝ) - ((L3709Lo i).toQ : ℝ) ≤ ((L3709Wq i).toQ : ℝ) := by
  intro i
  have h : (L3709Cq i).toQ - (L3709Lo i).toQ ≤ (L3709Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3709Hwhi : ∀ i, ((L3709Hi i).toQ : ℝ) - ((L3709Cq i).toQ : ℝ) ≤ ((L3709Wq i).toQ : ℝ) := by
  intro i
  have h : (L3709Hi i).toQ - (L3709Cq i).toQ ≤ (L3709Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3709Ctx : NLCtx L3709Cert :=
  mkCtx L3709Cert L3709Hlo L3709Hhi L3709Hwlo L3709Hwhi

/-- **The packed terminal accepts `L3709`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3709Term : pCheckTerm L3709W L3709Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3709TermPos : ∀ x ∈ L3709Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3709Ctx) L3709W_le L3709W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3709Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3709Shape pshapes_len)
    L3709Shape hpos hfoldPS L3709Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3709Bank {x : Fin 6 → ℝ} (hx : x ∈ L3709Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3709TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3710 -/

def L3710Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3710Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3710Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3710Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3710Cert : NLICert6 := mkRad2Cert L3710Lo L3710Hi L3710Cq L3710Wq

def L3710W : Fin 6 → PInt := rad2W L3710Cert

theorem L3710W_le : ∀ i, (L3710Cert.wq i).toQ ≤ (L3710W i).toQ := rad2W_le _

theorem L3710W_nonneg : ∀ i, 0 ≤ (L3710Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3710Wq i).toQ := by fin_cases i <;> norm_num [L3710Wq, QR.toQ]
  exact h

theorem L3710Shape : L3710Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3710Hlo : ∀ i, ((L3710Lo i).toQ : ℝ) ≤ ((L3710Cq i).toQ : ℝ) := by
  intro i
  have h : (L3710Lo i).toQ ≤ (L3710Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3710Hhi : ∀ i, ((L3710Cq i).toQ : ℝ) ≤ ((L3710Hi i).toQ : ℝ) := by
  intro i
  have h : (L3710Cq i).toQ ≤ (L3710Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3710Hwlo : ∀ i, ((L3710Cq i).toQ : ℝ) - ((L3710Lo i).toQ : ℝ) ≤ ((L3710Wq i).toQ : ℝ) := by
  intro i
  have h : (L3710Cq i).toQ - (L3710Lo i).toQ ≤ (L3710Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3710Hwhi : ∀ i, ((L3710Hi i).toQ : ℝ) - ((L3710Cq i).toQ : ℝ) ≤ ((L3710Wq i).toQ : ℝ) := by
  intro i
  have h : (L3710Hi i).toQ - (L3710Cq i).toQ ≤ (L3710Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3710Ctx : NLCtx L3710Cert :=
  mkCtx L3710Cert L3710Hlo L3710Hhi L3710Hwlo L3710Hwhi

/-- **The packed terminal accepts `L3710`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3710Term : pCheckTerm L3710W L3710Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3710TermPos : ∀ x ∈ L3710Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3710Ctx) L3710W_le L3710W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3710Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3710Shape pshapes_len)
    L3710Shape hpos hfoldPS L3710Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3710Bank {x : Fin 6 → ℝ} (hx : x ∈ L3710Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3710TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3711 -/

def L3711Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3711Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3711Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3711Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3711Cert : NLICert6 := mkRad2Cert L3711Lo L3711Hi L3711Cq L3711Wq

def L3711W : Fin 6 → PInt := rad2W L3711Cert

theorem L3711W_le : ∀ i, (L3711Cert.wq i).toQ ≤ (L3711W i).toQ := rad2W_le _

theorem L3711W_nonneg : ∀ i, 0 ≤ (L3711Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3711Wq i).toQ := by fin_cases i <;> norm_num [L3711Wq, QR.toQ]
  exact h

theorem L3711Shape : L3711Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3711Hlo : ∀ i, ((L3711Lo i).toQ : ℝ) ≤ ((L3711Cq i).toQ : ℝ) := by
  intro i
  have h : (L3711Lo i).toQ ≤ (L3711Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3711Hhi : ∀ i, ((L3711Cq i).toQ : ℝ) ≤ ((L3711Hi i).toQ : ℝ) := by
  intro i
  have h : (L3711Cq i).toQ ≤ (L3711Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3711Hwlo : ∀ i, ((L3711Cq i).toQ : ℝ) - ((L3711Lo i).toQ : ℝ) ≤ ((L3711Wq i).toQ : ℝ) := by
  intro i
  have h : (L3711Cq i).toQ - (L3711Lo i).toQ ≤ (L3711Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3711Hwhi : ∀ i, ((L3711Hi i).toQ : ℝ) - ((L3711Cq i).toQ : ℝ) ≤ ((L3711Wq i).toQ : ℝ) := by
  intro i
  have h : (L3711Hi i).toQ - (L3711Cq i).toQ ≤ (L3711Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3711Ctx : NLCtx L3711Cert :=
  mkCtx L3711Cert L3711Hlo L3711Hhi L3711Hwlo L3711Hwhi

/-- **The packed terminal accepts `L3711`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3711Term : pCheckTerm L3711W L3711Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3711TermPos : ∀ x ∈ L3711Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3711Ctx) L3711W_le L3711W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3711Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3711Shape pshapes_len)
    L3711Shape hpos hfoldPS L3711Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3711Bank {x : Fin 6 → ℝ} (hx : x ∈ L3711Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3711TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
