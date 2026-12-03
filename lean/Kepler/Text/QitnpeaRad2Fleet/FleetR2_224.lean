/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_224 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3584 -/

def L3584Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3584Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3584Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3584Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3584Cert : NLICert6 := mkRad2Cert L3584Lo L3584Hi L3584Cq L3584Wq

def L3584W : Fin 6 → PInt := rad2W L3584Cert

theorem L3584W_le : ∀ i, (L3584Cert.wq i).toQ ≤ (L3584W i).toQ := rad2W_le _

theorem L3584W_nonneg : ∀ i, 0 ≤ (L3584Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3584Wq i).toQ := by fin_cases i <;> norm_num [L3584Wq, QR.toQ]
  exact h

theorem L3584Shape : L3584Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3584Hlo : ∀ i, ((L3584Lo i).toQ : ℝ) ≤ ((L3584Cq i).toQ : ℝ) := by
  intro i
  have h : (L3584Lo i).toQ ≤ (L3584Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3584Hhi : ∀ i, ((L3584Cq i).toQ : ℝ) ≤ ((L3584Hi i).toQ : ℝ) := by
  intro i
  have h : (L3584Cq i).toQ ≤ (L3584Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3584Hwlo : ∀ i, ((L3584Cq i).toQ : ℝ) - ((L3584Lo i).toQ : ℝ) ≤ ((L3584Wq i).toQ : ℝ) := by
  intro i
  have h : (L3584Cq i).toQ - (L3584Lo i).toQ ≤ (L3584Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3584Hwhi : ∀ i, ((L3584Hi i).toQ : ℝ) - ((L3584Cq i).toQ : ℝ) ≤ ((L3584Wq i).toQ : ℝ) := by
  intro i
  have h : (L3584Hi i).toQ - (L3584Cq i).toQ ≤ (L3584Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3584Ctx : NLCtx L3584Cert :=
  mkCtx L3584Cert L3584Hlo L3584Hhi L3584Hwlo L3584Hwhi

/-- **The packed terminal accepts `L3584`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3584Term : pCheckTerm L3584W L3584Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3584TermPos : ∀ x ∈ L3584Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3584Ctx) L3584W_le L3584W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3584Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3584Shape pshapes_len)
    L3584Shape hpos hfoldPS L3584Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3584Bank {x : Fin 6 → ℝ} (hx : x ∈ L3584Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3584TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3585 -/

def L3585Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3585Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3585Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3585Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3585Cert : NLICert6 := mkRad2Cert L3585Lo L3585Hi L3585Cq L3585Wq

def L3585W : Fin 6 → PInt := rad2W L3585Cert

theorem L3585W_le : ∀ i, (L3585Cert.wq i).toQ ≤ (L3585W i).toQ := rad2W_le _

theorem L3585W_nonneg : ∀ i, 0 ≤ (L3585Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3585Wq i).toQ := by fin_cases i <;> norm_num [L3585Wq, QR.toQ]
  exact h

theorem L3585Shape : L3585Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3585Hlo : ∀ i, ((L3585Lo i).toQ : ℝ) ≤ ((L3585Cq i).toQ : ℝ) := by
  intro i
  have h : (L3585Lo i).toQ ≤ (L3585Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3585Hhi : ∀ i, ((L3585Cq i).toQ : ℝ) ≤ ((L3585Hi i).toQ : ℝ) := by
  intro i
  have h : (L3585Cq i).toQ ≤ (L3585Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3585Hwlo : ∀ i, ((L3585Cq i).toQ : ℝ) - ((L3585Lo i).toQ : ℝ) ≤ ((L3585Wq i).toQ : ℝ) := by
  intro i
  have h : (L3585Cq i).toQ - (L3585Lo i).toQ ≤ (L3585Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3585Hwhi : ∀ i, ((L3585Hi i).toQ : ℝ) - ((L3585Cq i).toQ : ℝ) ≤ ((L3585Wq i).toQ : ℝ) := by
  intro i
  have h : (L3585Hi i).toQ - (L3585Cq i).toQ ≤ (L3585Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3585Ctx : NLCtx L3585Cert :=
  mkCtx L3585Cert L3585Hlo L3585Hhi L3585Hwlo L3585Hwhi

/-- **The packed terminal accepts `L3585`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3585Term : pCheckTerm L3585W L3585Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3585TermPos : ∀ x ∈ L3585Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3585Ctx) L3585W_le L3585W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3585Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3585Shape pshapes_len)
    L3585Shape hpos hfoldPS L3585Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3585Bank {x : Fin 6 → ℝ} (hx : x ∈ L3585Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3585TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3586 -/

def L3586Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3586Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3586Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3586Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3586Cert : NLICert6 := mkRad2Cert L3586Lo L3586Hi L3586Cq L3586Wq

def L3586W : Fin 6 → PInt := rad2W L3586Cert

theorem L3586W_le : ∀ i, (L3586Cert.wq i).toQ ≤ (L3586W i).toQ := rad2W_le _

theorem L3586W_nonneg : ∀ i, 0 ≤ (L3586Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3586Wq i).toQ := by fin_cases i <;> norm_num [L3586Wq, QR.toQ]
  exact h

theorem L3586Shape : L3586Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3586Hlo : ∀ i, ((L3586Lo i).toQ : ℝ) ≤ ((L3586Cq i).toQ : ℝ) := by
  intro i
  have h : (L3586Lo i).toQ ≤ (L3586Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3586Hhi : ∀ i, ((L3586Cq i).toQ : ℝ) ≤ ((L3586Hi i).toQ : ℝ) := by
  intro i
  have h : (L3586Cq i).toQ ≤ (L3586Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3586Hwlo : ∀ i, ((L3586Cq i).toQ : ℝ) - ((L3586Lo i).toQ : ℝ) ≤ ((L3586Wq i).toQ : ℝ) := by
  intro i
  have h : (L3586Cq i).toQ - (L3586Lo i).toQ ≤ (L3586Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3586Hwhi : ∀ i, ((L3586Hi i).toQ : ℝ) - ((L3586Cq i).toQ : ℝ) ≤ ((L3586Wq i).toQ : ℝ) := by
  intro i
  have h : (L3586Hi i).toQ - (L3586Cq i).toQ ≤ (L3586Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3586Ctx : NLCtx L3586Cert :=
  mkCtx L3586Cert L3586Hlo L3586Hhi L3586Hwlo L3586Hwhi

/-- **The packed terminal accepts `L3586`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3586Term : pCheckTerm L3586W L3586Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3586TermPos : ∀ x ∈ L3586Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3586Ctx) L3586W_le L3586W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3586Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3586Shape pshapes_len)
    L3586Shape hpos hfoldPS L3586Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3586Bank {x : Fin 6 → ℝ} (hx : x ∈ L3586Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3586TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3587 -/

def L3587Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3587Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3587Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3587Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3587Cert : NLICert6 := mkRad2Cert L3587Lo L3587Hi L3587Cq L3587Wq

def L3587W : Fin 6 → PInt := rad2W L3587Cert

theorem L3587W_le : ∀ i, (L3587Cert.wq i).toQ ≤ (L3587W i).toQ := rad2W_le _

theorem L3587W_nonneg : ∀ i, 0 ≤ (L3587Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3587Wq i).toQ := by fin_cases i <;> norm_num [L3587Wq, QR.toQ]
  exact h

theorem L3587Shape : L3587Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3587Hlo : ∀ i, ((L3587Lo i).toQ : ℝ) ≤ ((L3587Cq i).toQ : ℝ) := by
  intro i
  have h : (L3587Lo i).toQ ≤ (L3587Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3587Hhi : ∀ i, ((L3587Cq i).toQ : ℝ) ≤ ((L3587Hi i).toQ : ℝ) := by
  intro i
  have h : (L3587Cq i).toQ ≤ (L3587Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3587Hwlo : ∀ i, ((L3587Cq i).toQ : ℝ) - ((L3587Lo i).toQ : ℝ) ≤ ((L3587Wq i).toQ : ℝ) := by
  intro i
  have h : (L3587Cq i).toQ - (L3587Lo i).toQ ≤ (L3587Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3587Hwhi : ∀ i, ((L3587Hi i).toQ : ℝ) - ((L3587Cq i).toQ : ℝ) ≤ ((L3587Wq i).toQ : ℝ) := by
  intro i
  have h : (L3587Hi i).toQ - (L3587Cq i).toQ ≤ (L3587Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3587Ctx : NLCtx L3587Cert :=
  mkCtx L3587Cert L3587Hlo L3587Hhi L3587Hwlo L3587Hwhi

/-- **The packed terminal accepts `L3587`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3587Term : pCheckTerm L3587W L3587Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3587TermPos : ∀ x ∈ L3587Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3587Ctx) L3587W_le L3587W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3587Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3587Shape pshapes_len)
    L3587Shape hpos hfoldPS L3587Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3587Bank {x : Fin 6 → ℝ} (hx : x ∈ L3587Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3587TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3588 -/

def L3588Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3588Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3588Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3588Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3588Cert : NLICert6 := mkRad2Cert L3588Lo L3588Hi L3588Cq L3588Wq

def L3588W : Fin 6 → PInt := rad2W L3588Cert

theorem L3588W_le : ∀ i, (L3588Cert.wq i).toQ ≤ (L3588W i).toQ := rad2W_le _

theorem L3588W_nonneg : ∀ i, 0 ≤ (L3588Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3588Wq i).toQ := by fin_cases i <;> norm_num [L3588Wq, QR.toQ]
  exact h

theorem L3588Shape : L3588Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3588Hlo : ∀ i, ((L3588Lo i).toQ : ℝ) ≤ ((L3588Cq i).toQ : ℝ) := by
  intro i
  have h : (L3588Lo i).toQ ≤ (L3588Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3588Hhi : ∀ i, ((L3588Cq i).toQ : ℝ) ≤ ((L3588Hi i).toQ : ℝ) := by
  intro i
  have h : (L3588Cq i).toQ ≤ (L3588Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3588Hwlo : ∀ i, ((L3588Cq i).toQ : ℝ) - ((L3588Lo i).toQ : ℝ) ≤ ((L3588Wq i).toQ : ℝ) := by
  intro i
  have h : (L3588Cq i).toQ - (L3588Lo i).toQ ≤ (L3588Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3588Hwhi : ∀ i, ((L3588Hi i).toQ : ℝ) - ((L3588Cq i).toQ : ℝ) ≤ ((L3588Wq i).toQ : ℝ) := by
  intro i
  have h : (L3588Hi i).toQ - (L3588Cq i).toQ ≤ (L3588Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3588Ctx : NLCtx L3588Cert :=
  mkCtx L3588Cert L3588Hlo L3588Hhi L3588Hwlo L3588Hwhi

/-- **The packed terminal accepts `L3588`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3588Term : pCheckTerm L3588W L3588Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3588TermPos : ∀ x ∈ L3588Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3588Ctx) L3588W_le L3588W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3588Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3588Shape pshapes_len)
    L3588Shape hpos hfoldPS L3588Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3588Bank {x : Fin 6 → ℝ} (hx : x ∈ L3588Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3588TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3589 -/

def L3589Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3589Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3589Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3589Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3589Cert : NLICert6 := mkRad2Cert L3589Lo L3589Hi L3589Cq L3589Wq

def L3589W : Fin 6 → PInt := rad2W L3589Cert

theorem L3589W_le : ∀ i, (L3589Cert.wq i).toQ ≤ (L3589W i).toQ := rad2W_le _

theorem L3589W_nonneg : ∀ i, 0 ≤ (L3589Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3589Wq i).toQ := by fin_cases i <;> norm_num [L3589Wq, QR.toQ]
  exact h

theorem L3589Shape : L3589Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3589Hlo : ∀ i, ((L3589Lo i).toQ : ℝ) ≤ ((L3589Cq i).toQ : ℝ) := by
  intro i
  have h : (L3589Lo i).toQ ≤ (L3589Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3589Hhi : ∀ i, ((L3589Cq i).toQ : ℝ) ≤ ((L3589Hi i).toQ : ℝ) := by
  intro i
  have h : (L3589Cq i).toQ ≤ (L3589Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3589Hwlo : ∀ i, ((L3589Cq i).toQ : ℝ) - ((L3589Lo i).toQ : ℝ) ≤ ((L3589Wq i).toQ : ℝ) := by
  intro i
  have h : (L3589Cq i).toQ - (L3589Lo i).toQ ≤ (L3589Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3589Hwhi : ∀ i, ((L3589Hi i).toQ : ℝ) - ((L3589Cq i).toQ : ℝ) ≤ ((L3589Wq i).toQ : ℝ) := by
  intro i
  have h : (L3589Hi i).toQ - (L3589Cq i).toQ ≤ (L3589Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3589Ctx : NLCtx L3589Cert :=
  mkCtx L3589Cert L3589Hlo L3589Hhi L3589Hwlo L3589Hwhi

/-- **The packed terminal accepts `L3589`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3589Term : pCheckTerm L3589W L3589Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3589TermPos : ∀ x ∈ L3589Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3589Ctx) L3589W_le L3589W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3589Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3589Shape pshapes_len)
    L3589Shape hpos hfoldPS L3589Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3589Bank {x : Fin 6 → ℝ} (hx : x ∈ L3589Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3589TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3590 -/

def L3590Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3590Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3590Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3590Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3590Cert : NLICert6 := mkRad2Cert L3590Lo L3590Hi L3590Cq L3590Wq

def L3590W : Fin 6 → PInt := rad2W L3590Cert

theorem L3590W_le : ∀ i, (L3590Cert.wq i).toQ ≤ (L3590W i).toQ := rad2W_le _

theorem L3590W_nonneg : ∀ i, 0 ≤ (L3590Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3590Wq i).toQ := by fin_cases i <;> norm_num [L3590Wq, QR.toQ]
  exact h

theorem L3590Shape : L3590Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3590Hlo : ∀ i, ((L3590Lo i).toQ : ℝ) ≤ ((L3590Cq i).toQ : ℝ) := by
  intro i
  have h : (L3590Lo i).toQ ≤ (L3590Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3590Hhi : ∀ i, ((L3590Cq i).toQ : ℝ) ≤ ((L3590Hi i).toQ : ℝ) := by
  intro i
  have h : (L3590Cq i).toQ ≤ (L3590Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3590Hwlo : ∀ i, ((L3590Cq i).toQ : ℝ) - ((L3590Lo i).toQ : ℝ) ≤ ((L3590Wq i).toQ : ℝ) := by
  intro i
  have h : (L3590Cq i).toQ - (L3590Lo i).toQ ≤ (L3590Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3590Hwhi : ∀ i, ((L3590Hi i).toQ : ℝ) - ((L3590Cq i).toQ : ℝ) ≤ ((L3590Wq i).toQ : ℝ) := by
  intro i
  have h : (L3590Hi i).toQ - (L3590Cq i).toQ ≤ (L3590Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3590Ctx : NLCtx L3590Cert :=
  mkCtx L3590Cert L3590Hlo L3590Hhi L3590Hwlo L3590Hwhi

/-- **The packed terminal accepts `L3590`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3590Term : pCheckTerm L3590W L3590Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3590TermPos : ∀ x ∈ L3590Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3590Ctx) L3590W_le L3590W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3590Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3590Shape pshapes_len)
    L3590Shape hpos hfoldPS L3590Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3590Bank {x : Fin 6 → ℝ} (hx : x ∈ L3590Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3590TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3591 -/

def L3591Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3591Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3591Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3591Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3591Cert : NLICert6 := mkRad2Cert L3591Lo L3591Hi L3591Cq L3591Wq

def L3591W : Fin 6 → PInt := rad2W L3591Cert

theorem L3591W_le : ∀ i, (L3591Cert.wq i).toQ ≤ (L3591W i).toQ := rad2W_le _

theorem L3591W_nonneg : ∀ i, 0 ≤ (L3591Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3591Wq i).toQ := by fin_cases i <;> norm_num [L3591Wq, QR.toQ]
  exact h

theorem L3591Shape : L3591Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3591Hlo : ∀ i, ((L3591Lo i).toQ : ℝ) ≤ ((L3591Cq i).toQ : ℝ) := by
  intro i
  have h : (L3591Lo i).toQ ≤ (L3591Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3591Hhi : ∀ i, ((L3591Cq i).toQ : ℝ) ≤ ((L3591Hi i).toQ : ℝ) := by
  intro i
  have h : (L3591Cq i).toQ ≤ (L3591Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3591Hwlo : ∀ i, ((L3591Cq i).toQ : ℝ) - ((L3591Lo i).toQ : ℝ) ≤ ((L3591Wq i).toQ : ℝ) := by
  intro i
  have h : (L3591Cq i).toQ - (L3591Lo i).toQ ≤ (L3591Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3591Hwhi : ∀ i, ((L3591Hi i).toQ : ℝ) - ((L3591Cq i).toQ : ℝ) ≤ ((L3591Wq i).toQ : ℝ) := by
  intro i
  have h : (L3591Hi i).toQ - (L3591Cq i).toQ ≤ (L3591Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3591Ctx : NLCtx L3591Cert :=
  mkCtx L3591Cert L3591Hlo L3591Hhi L3591Hwlo L3591Hwhi

/-- **The packed terminal accepts `L3591`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3591Term : pCheckTerm L3591W L3591Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3591TermPos : ∀ x ∈ L3591Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3591Ctx) L3591W_le L3591W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3591Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3591Shape pshapes_len)
    L3591Shape hpos hfoldPS L3591Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3591Bank {x : Fin 6 → ℝ} (hx : x ∈ L3591Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3591TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3592 -/

def L3592Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3592Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3592Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3592Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3592Cert : NLICert6 := mkRad2Cert L3592Lo L3592Hi L3592Cq L3592Wq

def L3592W : Fin 6 → PInt := rad2W L3592Cert

theorem L3592W_le : ∀ i, (L3592Cert.wq i).toQ ≤ (L3592W i).toQ := rad2W_le _

theorem L3592W_nonneg : ∀ i, 0 ≤ (L3592Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3592Wq i).toQ := by fin_cases i <;> norm_num [L3592Wq, QR.toQ]
  exact h

theorem L3592Shape : L3592Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3592Hlo : ∀ i, ((L3592Lo i).toQ : ℝ) ≤ ((L3592Cq i).toQ : ℝ) := by
  intro i
  have h : (L3592Lo i).toQ ≤ (L3592Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3592Hhi : ∀ i, ((L3592Cq i).toQ : ℝ) ≤ ((L3592Hi i).toQ : ℝ) := by
  intro i
  have h : (L3592Cq i).toQ ≤ (L3592Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3592Hwlo : ∀ i, ((L3592Cq i).toQ : ℝ) - ((L3592Lo i).toQ : ℝ) ≤ ((L3592Wq i).toQ : ℝ) := by
  intro i
  have h : (L3592Cq i).toQ - (L3592Lo i).toQ ≤ (L3592Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3592Hwhi : ∀ i, ((L3592Hi i).toQ : ℝ) - ((L3592Cq i).toQ : ℝ) ≤ ((L3592Wq i).toQ : ℝ) := by
  intro i
  have h : (L3592Hi i).toQ - (L3592Cq i).toQ ≤ (L3592Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3592Ctx : NLCtx L3592Cert :=
  mkCtx L3592Cert L3592Hlo L3592Hhi L3592Hwlo L3592Hwhi

/-- **The packed terminal accepts `L3592`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3592Term : pCheckTerm L3592W L3592Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3592TermPos : ∀ x ∈ L3592Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3592Ctx) L3592W_le L3592W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3592Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3592Shape pshapes_len)
    L3592Shape hpos hfoldPS L3592Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3592Bank {x : Fin 6 → ℝ} (hx : x ∈ L3592Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3592TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3593 -/

def L3593Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3593Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3593Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3593Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3593Cert : NLICert6 := mkRad2Cert L3593Lo L3593Hi L3593Cq L3593Wq

def L3593W : Fin 6 → PInt := rad2W L3593Cert

theorem L3593W_le : ∀ i, (L3593Cert.wq i).toQ ≤ (L3593W i).toQ := rad2W_le _

theorem L3593W_nonneg : ∀ i, 0 ≤ (L3593Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3593Wq i).toQ := by fin_cases i <;> norm_num [L3593Wq, QR.toQ]
  exact h

theorem L3593Shape : L3593Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3593Hlo : ∀ i, ((L3593Lo i).toQ : ℝ) ≤ ((L3593Cq i).toQ : ℝ) := by
  intro i
  have h : (L3593Lo i).toQ ≤ (L3593Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3593Hhi : ∀ i, ((L3593Cq i).toQ : ℝ) ≤ ((L3593Hi i).toQ : ℝ) := by
  intro i
  have h : (L3593Cq i).toQ ≤ (L3593Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3593Hwlo : ∀ i, ((L3593Cq i).toQ : ℝ) - ((L3593Lo i).toQ : ℝ) ≤ ((L3593Wq i).toQ : ℝ) := by
  intro i
  have h : (L3593Cq i).toQ - (L3593Lo i).toQ ≤ (L3593Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3593Hwhi : ∀ i, ((L3593Hi i).toQ : ℝ) - ((L3593Cq i).toQ : ℝ) ≤ ((L3593Wq i).toQ : ℝ) := by
  intro i
  have h : (L3593Hi i).toQ - (L3593Cq i).toQ ≤ (L3593Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3593Ctx : NLCtx L3593Cert :=
  mkCtx L3593Cert L3593Hlo L3593Hhi L3593Hwlo L3593Hwhi

/-- **The packed terminal accepts `L3593`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3593Term : pCheckTerm L3593W L3593Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3593TermPos : ∀ x ∈ L3593Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3593Ctx) L3593W_le L3593W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3593Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3593Shape pshapes_len)
    L3593Shape hpos hfoldPS L3593Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3593Bank {x : Fin 6 → ℝ} (hx : x ∈ L3593Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3593TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3594 -/

def L3594Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3594Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3594Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3594Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3594Cert : NLICert6 := mkRad2Cert L3594Lo L3594Hi L3594Cq L3594Wq

def L3594W : Fin 6 → PInt := rad2W L3594Cert

theorem L3594W_le : ∀ i, (L3594Cert.wq i).toQ ≤ (L3594W i).toQ := rad2W_le _

theorem L3594W_nonneg : ∀ i, 0 ≤ (L3594Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3594Wq i).toQ := by fin_cases i <;> norm_num [L3594Wq, QR.toQ]
  exact h

theorem L3594Shape : L3594Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3594Hlo : ∀ i, ((L3594Lo i).toQ : ℝ) ≤ ((L3594Cq i).toQ : ℝ) := by
  intro i
  have h : (L3594Lo i).toQ ≤ (L3594Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3594Hhi : ∀ i, ((L3594Cq i).toQ : ℝ) ≤ ((L3594Hi i).toQ : ℝ) := by
  intro i
  have h : (L3594Cq i).toQ ≤ (L3594Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3594Hwlo : ∀ i, ((L3594Cq i).toQ : ℝ) - ((L3594Lo i).toQ : ℝ) ≤ ((L3594Wq i).toQ : ℝ) := by
  intro i
  have h : (L3594Cq i).toQ - (L3594Lo i).toQ ≤ (L3594Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3594Hwhi : ∀ i, ((L3594Hi i).toQ : ℝ) - ((L3594Cq i).toQ : ℝ) ≤ ((L3594Wq i).toQ : ℝ) := by
  intro i
  have h : (L3594Hi i).toQ - (L3594Cq i).toQ ≤ (L3594Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3594Ctx : NLCtx L3594Cert :=
  mkCtx L3594Cert L3594Hlo L3594Hhi L3594Hwlo L3594Hwhi

/-- **The packed terminal accepts `L3594`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3594Term : pCheckTerm L3594W L3594Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3594TermPos : ∀ x ∈ L3594Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3594Ctx) L3594W_le L3594W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3594Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3594Shape pshapes_len)
    L3594Shape hpos hfoldPS L3594Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3594Bank {x : Fin 6 → ℝ} (hx : x ∈ L3594Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3594TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3595 -/

def L3595Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3595Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3595Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3595Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3595Cert : NLICert6 := mkRad2Cert L3595Lo L3595Hi L3595Cq L3595Wq

def L3595W : Fin 6 → PInt := rad2W L3595Cert

theorem L3595W_le : ∀ i, (L3595Cert.wq i).toQ ≤ (L3595W i).toQ := rad2W_le _

theorem L3595W_nonneg : ∀ i, 0 ≤ (L3595Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3595Wq i).toQ := by fin_cases i <;> norm_num [L3595Wq, QR.toQ]
  exact h

theorem L3595Shape : L3595Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3595Hlo : ∀ i, ((L3595Lo i).toQ : ℝ) ≤ ((L3595Cq i).toQ : ℝ) := by
  intro i
  have h : (L3595Lo i).toQ ≤ (L3595Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3595Hhi : ∀ i, ((L3595Cq i).toQ : ℝ) ≤ ((L3595Hi i).toQ : ℝ) := by
  intro i
  have h : (L3595Cq i).toQ ≤ (L3595Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3595Hwlo : ∀ i, ((L3595Cq i).toQ : ℝ) - ((L3595Lo i).toQ : ℝ) ≤ ((L3595Wq i).toQ : ℝ) := by
  intro i
  have h : (L3595Cq i).toQ - (L3595Lo i).toQ ≤ (L3595Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3595Hwhi : ∀ i, ((L3595Hi i).toQ : ℝ) - ((L3595Cq i).toQ : ℝ) ≤ ((L3595Wq i).toQ : ℝ) := by
  intro i
  have h : (L3595Hi i).toQ - (L3595Cq i).toQ ≤ (L3595Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3595Ctx : NLCtx L3595Cert :=
  mkCtx L3595Cert L3595Hlo L3595Hhi L3595Hwlo L3595Hwhi

/-- **The packed terminal accepts `L3595`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3595Term : pCheckTerm L3595W L3595Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3595TermPos : ∀ x ∈ L3595Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3595Ctx) L3595W_le L3595W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3595Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3595Shape pshapes_len)
    L3595Shape hpos hfoldPS L3595Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3595Bank {x : Fin 6 → ℝ} (hx : x ∈ L3595Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3595TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3596 -/

def L3596Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3596Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3596Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3596Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3596Cert : NLICert6 := mkRad2Cert L3596Lo L3596Hi L3596Cq L3596Wq

def L3596W : Fin 6 → PInt := rad2W L3596Cert

theorem L3596W_le : ∀ i, (L3596Cert.wq i).toQ ≤ (L3596W i).toQ := rad2W_le _

theorem L3596W_nonneg : ∀ i, 0 ≤ (L3596Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3596Wq i).toQ := by fin_cases i <;> norm_num [L3596Wq, QR.toQ]
  exact h

theorem L3596Shape : L3596Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3596Hlo : ∀ i, ((L3596Lo i).toQ : ℝ) ≤ ((L3596Cq i).toQ : ℝ) := by
  intro i
  have h : (L3596Lo i).toQ ≤ (L3596Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3596Hhi : ∀ i, ((L3596Cq i).toQ : ℝ) ≤ ((L3596Hi i).toQ : ℝ) := by
  intro i
  have h : (L3596Cq i).toQ ≤ (L3596Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3596Hwlo : ∀ i, ((L3596Cq i).toQ : ℝ) - ((L3596Lo i).toQ : ℝ) ≤ ((L3596Wq i).toQ : ℝ) := by
  intro i
  have h : (L3596Cq i).toQ - (L3596Lo i).toQ ≤ (L3596Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3596Hwhi : ∀ i, ((L3596Hi i).toQ : ℝ) - ((L3596Cq i).toQ : ℝ) ≤ ((L3596Wq i).toQ : ℝ) := by
  intro i
  have h : (L3596Hi i).toQ - (L3596Cq i).toQ ≤ (L3596Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3596Ctx : NLCtx L3596Cert :=
  mkCtx L3596Cert L3596Hlo L3596Hhi L3596Hwlo L3596Hwhi

/-- **The packed terminal accepts `L3596`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3596Term : pCheckTerm L3596W L3596Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3596TermPos : ∀ x ∈ L3596Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3596Ctx) L3596W_le L3596W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3596Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3596Shape pshapes_len)
    L3596Shape hpos hfoldPS L3596Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3596Bank {x : Fin 6 → ℝ} (hx : x ∈ L3596Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3596TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3597 -/

def L3597Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3597Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3597Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3597Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3597Cert : NLICert6 := mkRad2Cert L3597Lo L3597Hi L3597Cq L3597Wq

def L3597W : Fin 6 → PInt := rad2W L3597Cert

theorem L3597W_le : ∀ i, (L3597Cert.wq i).toQ ≤ (L3597W i).toQ := rad2W_le _

theorem L3597W_nonneg : ∀ i, 0 ≤ (L3597Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3597Wq i).toQ := by fin_cases i <;> norm_num [L3597Wq, QR.toQ]
  exact h

theorem L3597Shape : L3597Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3597Hlo : ∀ i, ((L3597Lo i).toQ : ℝ) ≤ ((L3597Cq i).toQ : ℝ) := by
  intro i
  have h : (L3597Lo i).toQ ≤ (L3597Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3597Hhi : ∀ i, ((L3597Cq i).toQ : ℝ) ≤ ((L3597Hi i).toQ : ℝ) := by
  intro i
  have h : (L3597Cq i).toQ ≤ (L3597Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3597Hwlo : ∀ i, ((L3597Cq i).toQ : ℝ) - ((L3597Lo i).toQ : ℝ) ≤ ((L3597Wq i).toQ : ℝ) := by
  intro i
  have h : (L3597Cq i).toQ - (L3597Lo i).toQ ≤ (L3597Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3597Hwhi : ∀ i, ((L3597Hi i).toQ : ℝ) - ((L3597Cq i).toQ : ℝ) ≤ ((L3597Wq i).toQ : ℝ) := by
  intro i
  have h : (L3597Hi i).toQ - (L3597Cq i).toQ ≤ (L3597Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3597Ctx : NLCtx L3597Cert :=
  mkCtx L3597Cert L3597Hlo L3597Hhi L3597Hwlo L3597Hwhi

/-- **The packed terminal accepts `L3597`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3597Term : pCheckTerm L3597W L3597Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3597TermPos : ∀ x ∈ L3597Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3597Ctx) L3597W_le L3597W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3597Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3597Shape pshapes_len)
    L3597Shape hpos hfoldPS L3597Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3597Bank {x : Fin 6 → ℝ} (hx : x ∈ L3597Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3597TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3598 -/

def L3598Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3598Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3598Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3598Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3598Cert : NLICert6 := mkRad2Cert L3598Lo L3598Hi L3598Cq L3598Wq

def L3598W : Fin 6 → PInt := rad2W L3598Cert

theorem L3598W_le : ∀ i, (L3598Cert.wq i).toQ ≤ (L3598W i).toQ := rad2W_le _

theorem L3598W_nonneg : ∀ i, 0 ≤ (L3598Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3598Wq i).toQ := by fin_cases i <;> norm_num [L3598Wq, QR.toQ]
  exact h

theorem L3598Shape : L3598Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3598Hlo : ∀ i, ((L3598Lo i).toQ : ℝ) ≤ ((L3598Cq i).toQ : ℝ) := by
  intro i
  have h : (L3598Lo i).toQ ≤ (L3598Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3598Hhi : ∀ i, ((L3598Cq i).toQ : ℝ) ≤ ((L3598Hi i).toQ : ℝ) := by
  intro i
  have h : (L3598Cq i).toQ ≤ (L3598Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3598Hwlo : ∀ i, ((L3598Cq i).toQ : ℝ) - ((L3598Lo i).toQ : ℝ) ≤ ((L3598Wq i).toQ : ℝ) := by
  intro i
  have h : (L3598Cq i).toQ - (L3598Lo i).toQ ≤ (L3598Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3598Hwhi : ∀ i, ((L3598Hi i).toQ : ℝ) - ((L3598Cq i).toQ : ℝ) ≤ ((L3598Wq i).toQ : ℝ) := by
  intro i
  have h : (L3598Hi i).toQ - (L3598Cq i).toQ ≤ (L3598Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3598Ctx : NLCtx L3598Cert :=
  mkCtx L3598Cert L3598Hlo L3598Hhi L3598Hwlo L3598Hwhi

/-- **The packed terminal accepts `L3598`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3598Term : pCheckTerm L3598W L3598Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3598TermPos : ∀ x ∈ L3598Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3598Ctx) L3598W_le L3598W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3598Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3598Shape pshapes_len)
    L3598Shape hpos hfoldPS L3598Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3598Bank {x : Fin 6 → ℝ} (hx : x ∈ L3598Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3598TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3599 -/

def L3599Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3599Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3599Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3599Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3599Cert : NLICert6 := mkRad2Cert L3599Lo L3599Hi L3599Cq L3599Wq

def L3599W : Fin 6 → PInt := rad2W L3599Cert

theorem L3599W_le : ∀ i, (L3599Cert.wq i).toQ ≤ (L3599W i).toQ := rad2W_le _

theorem L3599W_nonneg : ∀ i, 0 ≤ (L3599Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3599Wq i).toQ := by fin_cases i <;> norm_num [L3599Wq, QR.toQ]
  exact h

theorem L3599Shape : L3599Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3599Hlo : ∀ i, ((L3599Lo i).toQ : ℝ) ≤ ((L3599Cq i).toQ : ℝ) := by
  intro i
  have h : (L3599Lo i).toQ ≤ (L3599Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3599Hhi : ∀ i, ((L3599Cq i).toQ : ℝ) ≤ ((L3599Hi i).toQ : ℝ) := by
  intro i
  have h : (L3599Cq i).toQ ≤ (L3599Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3599Hwlo : ∀ i, ((L3599Cq i).toQ : ℝ) - ((L3599Lo i).toQ : ℝ) ≤ ((L3599Wq i).toQ : ℝ) := by
  intro i
  have h : (L3599Cq i).toQ - (L3599Lo i).toQ ≤ (L3599Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3599Hwhi : ∀ i, ((L3599Hi i).toQ : ℝ) - ((L3599Cq i).toQ : ℝ) ≤ ((L3599Wq i).toQ : ℝ) := by
  intro i
  have h : (L3599Hi i).toQ - (L3599Cq i).toQ ≤ (L3599Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3599Ctx : NLCtx L3599Cert :=
  mkCtx L3599Cert L3599Hlo L3599Hhi L3599Hwlo L3599Hwhi

/-- **The packed terminal accepts `L3599`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3599Term : pCheckTerm L3599W L3599Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3599TermPos : ∀ x ∈ L3599Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3599Ctx) L3599W_le L3599W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3599Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3599Shape pshapes_len)
    L3599Shape hpos hfoldPS L3599Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3599Bank {x : Fin 6 → ℝ} (hx : x ∈ L3599Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3599TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
