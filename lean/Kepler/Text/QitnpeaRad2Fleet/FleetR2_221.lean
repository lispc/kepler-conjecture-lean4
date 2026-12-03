/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_221 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3536 -/

def L3536Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3536Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3536Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3536Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3536Cert : NLICert6 := mkRad2Cert L3536Lo L3536Hi L3536Cq L3536Wq

def L3536W : Fin 6 → PInt := rad2W L3536Cert

theorem L3536W_le : ∀ i, (L3536Cert.wq i).toQ ≤ (L3536W i).toQ := rad2W_le _

theorem L3536W_nonneg : ∀ i, 0 ≤ (L3536Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3536Wq i).toQ := by fin_cases i <;> norm_num [L3536Wq, QR.toQ]
  exact h

theorem L3536Shape : L3536Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3536Hlo : ∀ i, ((L3536Lo i).toQ : ℝ) ≤ ((L3536Cq i).toQ : ℝ) := by
  intro i
  have h : (L3536Lo i).toQ ≤ (L3536Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3536Hhi : ∀ i, ((L3536Cq i).toQ : ℝ) ≤ ((L3536Hi i).toQ : ℝ) := by
  intro i
  have h : (L3536Cq i).toQ ≤ (L3536Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3536Hwlo : ∀ i, ((L3536Cq i).toQ : ℝ) - ((L3536Lo i).toQ : ℝ) ≤ ((L3536Wq i).toQ : ℝ) := by
  intro i
  have h : (L3536Cq i).toQ - (L3536Lo i).toQ ≤ (L3536Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3536Hwhi : ∀ i, ((L3536Hi i).toQ : ℝ) - ((L3536Cq i).toQ : ℝ) ≤ ((L3536Wq i).toQ : ℝ) := by
  intro i
  have h : (L3536Hi i).toQ - (L3536Cq i).toQ ≤ (L3536Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3536Ctx : NLCtx L3536Cert :=
  mkCtx L3536Cert L3536Hlo L3536Hhi L3536Hwlo L3536Hwhi

/-- **The packed terminal accepts `L3536`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3536Term : pCheckTerm L3536W L3536Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3536TermPos : ∀ x ∈ L3536Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3536Ctx) L3536W_le L3536W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3536Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3536Shape pshapes_len)
    L3536Shape hpos hfoldPS L3536Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3536Bank {x : Fin 6 → ℝ} (hx : x ∈ L3536Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3536TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3537 -/

def L3537Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L3537Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3537Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(48691 : Int), 19999⟩]
def L3537Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3537Cert : NLICert6 := mkRad2Cert L3537Lo L3537Hi L3537Cq L3537Wq

def L3537W : Fin 6 → PInt := rad2W L3537Cert

theorem L3537W_le : ∀ i, (L3537Cert.wq i).toQ ≤ (L3537W i).toQ := rad2W_le _

theorem L3537W_nonneg : ∀ i, 0 ≤ (L3537Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3537Wq i).toQ := by fin_cases i <;> norm_num [L3537Wq, QR.toQ]
  exact h

theorem L3537Shape : L3537Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3537Hlo : ∀ i, ((L3537Lo i).toQ : ℝ) ≤ ((L3537Cq i).toQ : ℝ) := by
  intro i
  have h : (L3537Lo i).toQ ≤ (L3537Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3537Hhi : ∀ i, ((L3537Cq i).toQ : ℝ) ≤ ((L3537Hi i).toQ : ℝ) := by
  intro i
  have h : (L3537Cq i).toQ ≤ (L3537Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3537Hwlo : ∀ i, ((L3537Cq i).toQ : ℝ) - ((L3537Lo i).toQ : ℝ) ≤ ((L3537Wq i).toQ : ℝ) := by
  intro i
  have h : (L3537Cq i).toQ - (L3537Lo i).toQ ≤ (L3537Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3537Hwhi : ∀ i, ((L3537Hi i).toQ : ℝ) - ((L3537Cq i).toQ : ℝ) ≤ ((L3537Wq i).toQ : ℝ) := by
  intro i
  have h : (L3537Hi i).toQ - (L3537Cq i).toQ ≤ (L3537Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3537Ctx : NLCtx L3537Cert :=
  mkCtx L3537Cert L3537Hlo L3537Hhi L3537Hwlo L3537Hwhi

/-- **The packed terminal accepts `L3537`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3537Term : pCheckTerm L3537W L3537Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3537TermPos : ∀ x ∈ L3537Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3537Ctx) L3537W_le L3537W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3537Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3537Shape pshapes_len)
    L3537Shape hpos hfoldPS L3537Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3537Bank {x : Fin 6 → ℝ} (hx : x ∈ L3537Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3537TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3538 -/

def L3538Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3538Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L3538Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(237661 : Int), 99999⟩]
def L3538Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3538Cert : NLICert6 := mkRad2Cert L3538Lo L3538Hi L3538Cq L3538Wq

def L3538W : Fin 6 → PInt := rad2W L3538Cert

theorem L3538W_le : ∀ i, (L3538Cert.wq i).toQ ≤ (L3538W i).toQ := rad2W_le _

theorem L3538W_nonneg : ∀ i, 0 ≤ (L3538Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3538Wq i).toQ := by fin_cases i <;> norm_num [L3538Wq, QR.toQ]
  exact h

theorem L3538Shape : L3538Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3538Hlo : ∀ i, ((L3538Lo i).toQ : ℝ) ≤ ((L3538Cq i).toQ : ℝ) := by
  intro i
  have h : (L3538Lo i).toQ ≤ (L3538Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3538Hhi : ∀ i, ((L3538Cq i).toQ : ℝ) ≤ ((L3538Hi i).toQ : ℝ) := by
  intro i
  have h : (L3538Cq i).toQ ≤ (L3538Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3538Hwlo : ∀ i, ((L3538Cq i).toQ : ℝ) - ((L3538Lo i).toQ : ℝ) ≤ ((L3538Wq i).toQ : ℝ) := by
  intro i
  have h : (L3538Cq i).toQ - (L3538Lo i).toQ ≤ (L3538Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3538Hwhi : ∀ i, ((L3538Hi i).toQ : ℝ) - ((L3538Cq i).toQ : ℝ) ≤ ((L3538Wq i).toQ : ℝ) := by
  intro i
  have h : (L3538Hi i).toQ - (L3538Cq i).toQ ≤ (L3538Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3538Ctx : NLCtx L3538Cert :=
  mkCtx L3538Cert L3538Hlo L3538Hhi L3538Hwlo L3538Hwhi

/-- **The packed terminal accepts `L3538`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3538Term : pCheckTerm L3538W L3538Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3538TermPos : ∀ x ∈ L3538Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3538Ctx) L3538W_le L3538W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3538Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3538Shape pshapes_len)
    L3538Shape hpos hfoldPS L3538Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3538Bank {x : Fin 6 → ℝ} (hx : x ∈ L3538Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3538TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3539 -/

def L3539Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L3539Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3539Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(48691 : Int), 19999⟩]
def L3539Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3539Cert : NLICert6 := mkRad2Cert L3539Lo L3539Hi L3539Cq L3539Wq

def L3539W : Fin 6 → PInt := rad2W L3539Cert

theorem L3539W_le : ∀ i, (L3539Cert.wq i).toQ ≤ (L3539W i).toQ := rad2W_le _

theorem L3539W_nonneg : ∀ i, 0 ≤ (L3539Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3539Wq i).toQ := by fin_cases i <;> norm_num [L3539Wq, QR.toQ]
  exact h

theorem L3539Shape : L3539Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3539Hlo : ∀ i, ((L3539Lo i).toQ : ℝ) ≤ ((L3539Cq i).toQ : ℝ) := by
  intro i
  have h : (L3539Lo i).toQ ≤ (L3539Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3539Hhi : ∀ i, ((L3539Cq i).toQ : ℝ) ≤ ((L3539Hi i).toQ : ℝ) := by
  intro i
  have h : (L3539Cq i).toQ ≤ (L3539Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3539Hwlo : ∀ i, ((L3539Cq i).toQ : ℝ) - ((L3539Lo i).toQ : ℝ) ≤ ((L3539Wq i).toQ : ℝ) := by
  intro i
  have h : (L3539Cq i).toQ - (L3539Lo i).toQ ≤ (L3539Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3539Hwhi : ∀ i, ((L3539Hi i).toQ : ℝ) - ((L3539Cq i).toQ : ℝ) ≤ ((L3539Wq i).toQ : ℝ) := by
  intro i
  have h : (L3539Hi i).toQ - (L3539Cq i).toQ ≤ (L3539Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3539Ctx : NLCtx L3539Cert :=
  mkCtx L3539Cert L3539Hlo L3539Hhi L3539Hwlo L3539Hwhi

/-- **The packed terminal accepts `L3539`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3539Term : pCheckTerm L3539W L3539Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3539TermPos : ∀ x ∈ L3539Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3539Ctx) L3539W_le L3539W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3539Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3539Shape pshapes_len)
    L3539Shape hpos hfoldPS L3539Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3539Bank {x : Fin 6 → ℝ} (hx : x ∈ L3539Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3539TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3540 -/

def L3540Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3540Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L3540Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(237661 : Int), 99999⟩]
def L3540Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3540Cert : NLICert6 := mkRad2Cert L3540Lo L3540Hi L3540Cq L3540Wq

def L3540W : Fin 6 → PInt := rad2W L3540Cert

theorem L3540W_le : ∀ i, (L3540Cert.wq i).toQ ≤ (L3540W i).toQ := rad2W_le _

theorem L3540W_nonneg : ∀ i, 0 ≤ (L3540Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3540Wq i).toQ := by fin_cases i <;> norm_num [L3540Wq, QR.toQ]
  exact h

theorem L3540Shape : L3540Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3540Hlo : ∀ i, ((L3540Lo i).toQ : ℝ) ≤ ((L3540Cq i).toQ : ℝ) := by
  intro i
  have h : (L3540Lo i).toQ ≤ (L3540Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3540Hhi : ∀ i, ((L3540Cq i).toQ : ℝ) ≤ ((L3540Hi i).toQ : ℝ) := by
  intro i
  have h : (L3540Cq i).toQ ≤ (L3540Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3540Hwlo : ∀ i, ((L3540Cq i).toQ : ℝ) - ((L3540Lo i).toQ : ℝ) ≤ ((L3540Wq i).toQ : ℝ) := by
  intro i
  have h : (L3540Cq i).toQ - (L3540Lo i).toQ ≤ (L3540Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3540Hwhi : ∀ i, ((L3540Hi i).toQ : ℝ) - ((L3540Cq i).toQ : ℝ) ≤ ((L3540Wq i).toQ : ℝ) := by
  intro i
  have h : (L3540Hi i).toQ - (L3540Cq i).toQ ≤ (L3540Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3540Ctx : NLCtx L3540Cert :=
  mkCtx L3540Cert L3540Hlo L3540Hhi L3540Hwlo L3540Hwhi

/-- **The packed terminal accepts `L3540`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3540Term : pCheckTerm L3540W L3540Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3540TermPos : ∀ x ∈ L3540Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3540Ctx) L3540W_le L3540W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3540Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3540Shape pshapes_len)
    L3540Shape hpos hfoldPS L3540Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3540Bank {x : Fin 6 → ℝ} (hx : x ∈ L3540Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3540TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3541 -/

def L3541Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L3541Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3541Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(48691 : Int), 19999⟩]
def L3541Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3541Cert : NLICert6 := mkRad2Cert L3541Lo L3541Hi L3541Cq L3541Wq

def L3541W : Fin 6 → PInt := rad2W L3541Cert

theorem L3541W_le : ∀ i, (L3541Cert.wq i).toQ ≤ (L3541W i).toQ := rad2W_le _

theorem L3541W_nonneg : ∀ i, 0 ≤ (L3541Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3541Wq i).toQ := by fin_cases i <;> norm_num [L3541Wq, QR.toQ]
  exact h

theorem L3541Shape : L3541Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3541Hlo : ∀ i, ((L3541Lo i).toQ : ℝ) ≤ ((L3541Cq i).toQ : ℝ) := by
  intro i
  have h : (L3541Lo i).toQ ≤ (L3541Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3541Hhi : ∀ i, ((L3541Cq i).toQ : ℝ) ≤ ((L3541Hi i).toQ : ℝ) := by
  intro i
  have h : (L3541Cq i).toQ ≤ (L3541Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3541Hwlo : ∀ i, ((L3541Cq i).toQ : ℝ) - ((L3541Lo i).toQ : ℝ) ≤ ((L3541Wq i).toQ : ℝ) := by
  intro i
  have h : (L3541Cq i).toQ - (L3541Lo i).toQ ≤ (L3541Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3541Hwhi : ∀ i, ((L3541Hi i).toQ : ℝ) - ((L3541Cq i).toQ : ℝ) ≤ ((L3541Wq i).toQ : ℝ) := by
  intro i
  have h : (L3541Hi i).toQ - (L3541Cq i).toQ ≤ (L3541Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3541Ctx : NLCtx L3541Cert :=
  mkCtx L3541Cert L3541Hlo L3541Hhi L3541Hwlo L3541Hwhi

/-- **The packed terminal accepts `L3541`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3541Term : pCheckTerm L3541W L3541Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3541TermPos : ∀ x ∈ L3541Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3541Ctx) L3541W_le L3541W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3541Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3541Shape pshapes_len)
    L3541Shape hpos hfoldPS L3541Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3541Bank {x : Fin 6 → ℝ} (hx : x ∈ L3541Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3541TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3542 -/

def L3542Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3542Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L3542Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(237661 : Int), 99999⟩]
def L3542Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3542Cert : NLICert6 := mkRad2Cert L3542Lo L3542Hi L3542Cq L3542Wq

def L3542W : Fin 6 → PInt := rad2W L3542Cert

theorem L3542W_le : ∀ i, (L3542Cert.wq i).toQ ≤ (L3542W i).toQ := rad2W_le _

theorem L3542W_nonneg : ∀ i, 0 ≤ (L3542Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3542Wq i).toQ := by fin_cases i <;> norm_num [L3542Wq, QR.toQ]
  exact h

theorem L3542Shape : L3542Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3542Hlo : ∀ i, ((L3542Lo i).toQ : ℝ) ≤ ((L3542Cq i).toQ : ℝ) := by
  intro i
  have h : (L3542Lo i).toQ ≤ (L3542Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3542Hhi : ∀ i, ((L3542Cq i).toQ : ℝ) ≤ ((L3542Hi i).toQ : ℝ) := by
  intro i
  have h : (L3542Cq i).toQ ≤ (L3542Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3542Hwlo : ∀ i, ((L3542Cq i).toQ : ℝ) - ((L3542Lo i).toQ : ℝ) ≤ ((L3542Wq i).toQ : ℝ) := by
  intro i
  have h : (L3542Cq i).toQ - (L3542Lo i).toQ ≤ (L3542Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3542Hwhi : ∀ i, ((L3542Hi i).toQ : ℝ) - ((L3542Cq i).toQ : ℝ) ≤ ((L3542Wq i).toQ : ℝ) := by
  intro i
  have h : (L3542Hi i).toQ - (L3542Cq i).toQ ≤ (L3542Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3542Ctx : NLCtx L3542Cert :=
  mkCtx L3542Cert L3542Hlo L3542Hhi L3542Hwlo L3542Hwhi

/-- **The packed terminal accepts `L3542`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3542Term : pCheckTerm L3542W L3542Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3542TermPos : ∀ x ∈ L3542Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3542Ctx) L3542W_le L3542W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3542Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3542Shape pshapes_len)
    L3542Shape hpos hfoldPS L3542Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3542Bank {x : Fin 6 → ℝ} (hx : x ∈ L3542Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3542TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3543 -/

def L3543Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L3543Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3543Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(48691 : Int), 19999⟩]
def L3543Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3543Cert : NLICert6 := mkRad2Cert L3543Lo L3543Hi L3543Cq L3543Wq

def L3543W : Fin 6 → PInt := rad2W L3543Cert

theorem L3543W_le : ∀ i, (L3543Cert.wq i).toQ ≤ (L3543W i).toQ := rad2W_le _

theorem L3543W_nonneg : ∀ i, 0 ≤ (L3543Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3543Wq i).toQ := by fin_cases i <;> norm_num [L3543Wq, QR.toQ]
  exact h

theorem L3543Shape : L3543Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3543Hlo : ∀ i, ((L3543Lo i).toQ : ℝ) ≤ ((L3543Cq i).toQ : ℝ) := by
  intro i
  have h : (L3543Lo i).toQ ≤ (L3543Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3543Hhi : ∀ i, ((L3543Cq i).toQ : ℝ) ≤ ((L3543Hi i).toQ : ℝ) := by
  intro i
  have h : (L3543Cq i).toQ ≤ (L3543Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3543Hwlo : ∀ i, ((L3543Cq i).toQ : ℝ) - ((L3543Lo i).toQ : ℝ) ≤ ((L3543Wq i).toQ : ℝ) := by
  intro i
  have h : (L3543Cq i).toQ - (L3543Lo i).toQ ≤ (L3543Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3543Hwhi : ∀ i, ((L3543Hi i).toQ : ℝ) - ((L3543Cq i).toQ : ℝ) ≤ ((L3543Wq i).toQ : ℝ) := by
  intro i
  have h : (L3543Hi i).toQ - (L3543Cq i).toQ ≤ (L3543Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3543Ctx : NLCtx L3543Cert :=
  mkCtx L3543Cert L3543Hlo L3543Hhi L3543Hwlo L3543Hwhi

/-- **The packed terminal accepts `L3543`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3543Term : pCheckTerm L3543W L3543Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3543TermPos : ∀ x ∈ L3543Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3543Ctx) L3543W_le L3543W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3543Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3543Shape pshapes_len)
    L3543Shape hpos hfoldPS L3543Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3543Bank {x : Fin 6 → ℝ} (hx : x ∈ L3543Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3543TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3544 -/

def L3544Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3544Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3544Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3544Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3544Cert : NLICert6 := mkRad2Cert L3544Lo L3544Hi L3544Cq L3544Wq

def L3544W : Fin 6 → PInt := rad2W L3544Cert

theorem L3544W_le : ∀ i, (L3544Cert.wq i).toQ ≤ (L3544W i).toQ := rad2W_le _

theorem L3544W_nonneg : ∀ i, 0 ≤ (L3544Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3544Wq i).toQ := by fin_cases i <;> norm_num [L3544Wq, QR.toQ]
  exact h

theorem L3544Shape : L3544Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3544Hlo : ∀ i, ((L3544Lo i).toQ : ℝ) ≤ ((L3544Cq i).toQ : ℝ) := by
  intro i
  have h : (L3544Lo i).toQ ≤ (L3544Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3544Hhi : ∀ i, ((L3544Cq i).toQ : ℝ) ≤ ((L3544Hi i).toQ : ℝ) := by
  intro i
  have h : (L3544Cq i).toQ ≤ (L3544Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3544Hwlo : ∀ i, ((L3544Cq i).toQ : ℝ) - ((L3544Lo i).toQ : ℝ) ≤ ((L3544Wq i).toQ : ℝ) := by
  intro i
  have h : (L3544Cq i).toQ - (L3544Lo i).toQ ≤ (L3544Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3544Hwhi : ∀ i, ((L3544Hi i).toQ : ℝ) - ((L3544Cq i).toQ : ℝ) ≤ ((L3544Wq i).toQ : ℝ) := by
  intro i
  have h : (L3544Hi i).toQ - (L3544Cq i).toQ ≤ (L3544Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3544Ctx : NLCtx L3544Cert :=
  mkCtx L3544Cert L3544Hlo L3544Hhi L3544Hwlo L3544Hwhi

/-- **The packed terminal accepts `L3544`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3544Term : pCheckTerm L3544W L3544Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3544TermPos : ∀ x ∈ L3544Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3544Ctx) L3544W_le L3544W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3544Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3544Shape pshapes_len)
    L3544Shape hpos hfoldPS L3544Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3544Bank {x : Fin 6 → ℝ} (hx : x ∈ L3544Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3544TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3545 -/

def L3545Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3545Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3545Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3545Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3545Cert : NLICert6 := mkRad2Cert L3545Lo L3545Hi L3545Cq L3545Wq

def L3545W : Fin 6 → PInt := rad2W L3545Cert

theorem L3545W_le : ∀ i, (L3545Cert.wq i).toQ ≤ (L3545W i).toQ := rad2W_le _

theorem L3545W_nonneg : ∀ i, 0 ≤ (L3545Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3545Wq i).toQ := by fin_cases i <;> norm_num [L3545Wq, QR.toQ]
  exact h

theorem L3545Shape : L3545Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3545Hlo : ∀ i, ((L3545Lo i).toQ : ℝ) ≤ ((L3545Cq i).toQ : ℝ) := by
  intro i
  have h : (L3545Lo i).toQ ≤ (L3545Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3545Hhi : ∀ i, ((L3545Cq i).toQ : ℝ) ≤ ((L3545Hi i).toQ : ℝ) := by
  intro i
  have h : (L3545Cq i).toQ ≤ (L3545Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3545Hwlo : ∀ i, ((L3545Cq i).toQ : ℝ) - ((L3545Lo i).toQ : ℝ) ≤ ((L3545Wq i).toQ : ℝ) := by
  intro i
  have h : (L3545Cq i).toQ - (L3545Lo i).toQ ≤ (L3545Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3545Hwhi : ∀ i, ((L3545Hi i).toQ : ℝ) - ((L3545Cq i).toQ : ℝ) ≤ ((L3545Wq i).toQ : ℝ) := by
  intro i
  have h : (L3545Hi i).toQ - (L3545Cq i).toQ ≤ (L3545Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3545Ctx : NLCtx L3545Cert :=
  mkCtx L3545Cert L3545Hlo L3545Hhi L3545Hwlo L3545Hwhi

/-- **The packed terminal accepts `L3545`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3545Term : pCheckTerm L3545W L3545Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3545TermPos : ∀ x ∈ L3545Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3545Ctx) L3545W_le L3545W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3545Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3545Shape pshapes_len)
    L3545Shape hpos hfoldPS L3545Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3545Bank {x : Fin 6 → ℝ} (hx : x ∈ L3545Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3545TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3546 -/

def L3546Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3546Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3546Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3546Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3546Cert : NLICert6 := mkRad2Cert L3546Lo L3546Hi L3546Cq L3546Wq

def L3546W : Fin 6 → PInt := rad2W L3546Cert

theorem L3546W_le : ∀ i, (L3546Cert.wq i).toQ ≤ (L3546W i).toQ := rad2W_le _

theorem L3546W_nonneg : ∀ i, 0 ≤ (L3546Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3546Wq i).toQ := by fin_cases i <;> norm_num [L3546Wq, QR.toQ]
  exact h

theorem L3546Shape : L3546Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3546Hlo : ∀ i, ((L3546Lo i).toQ : ℝ) ≤ ((L3546Cq i).toQ : ℝ) := by
  intro i
  have h : (L3546Lo i).toQ ≤ (L3546Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3546Hhi : ∀ i, ((L3546Cq i).toQ : ℝ) ≤ ((L3546Hi i).toQ : ℝ) := by
  intro i
  have h : (L3546Cq i).toQ ≤ (L3546Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3546Hwlo : ∀ i, ((L3546Cq i).toQ : ℝ) - ((L3546Lo i).toQ : ℝ) ≤ ((L3546Wq i).toQ : ℝ) := by
  intro i
  have h : (L3546Cq i).toQ - (L3546Lo i).toQ ≤ (L3546Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3546Hwhi : ∀ i, ((L3546Hi i).toQ : ℝ) - ((L3546Cq i).toQ : ℝ) ≤ ((L3546Wq i).toQ : ℝ) := by
  intro i
  have h : (L3546Hi i).toQ - (L3546Cq i).toQ ≤ (L3546Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3546Ctx : NLCtx L3546Cert :=
  mkCtx L3546Cert L3546Hlo L3546Hhi L3546Hwlo L3546Hwhi

/-- **The packed terminal accepts `L3546`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3546Term : pCheckTerm L3546W L3546Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3546TermPos : ∀ x ∈ L3546Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3546Ctx) L3546W_le L3546W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3546Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3546Shape pshapes_len)
    L3546Shape hpos hfoldPS L3546Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3546Bank {x : Fin 6 → ℝ} (hx : x ∈ L3546Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3546TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3547 -/

def L3547Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3547Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L3547Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(237661 : Int), 99999⟩]
def L3547Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3547Cert : NLICert6 := mkRad2Cert L3547Lo L3547Hi L3547Cq L3547Wq

def L3547W : Fin 6 → PInt := rad2W L3547Cert

theorem L3547W_le : ∀ i, (L3547Cert.wq i).toQ ≤ (L3547W i).toQ := rad2W_le _

theorem L3547W_nonneg : ∀ i, 0 ≤ (L3547Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3547Wq i).toQ := by fin_cases i <;> norm_num [L3547Wq, QR.toQ]
  exact h

theorem L3547Shape : L3547Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3547Hlo : ∀ i, ((L3547Lo i).toQ : ℝ) ≤ ((L3547Cq i).toQ : ℝ) := by
  intro i
  have h : (L3547Lo i).toQ ≤ (L3547Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3547Hhi : ∀ i, ((L3547Cq i).toQ : ℝ) ≤ ((L3547Hi i).toQ : ℝ) := by
  intro i
  have h : (L3547Cq i).toQ ≤ (L3547Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3547Hwlo : ∀ i, ((L3547Cq i).toQ : ℝ) - ((L3547Lo i).toQ : ℝ) ≤ ((L3547Wq i).toQ : ℝ) := by
  intro i
  have h : (L3547Cq i).toQ - (L3547Lo i).toQ ≤ (L3547Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3547Hwhi : ∀ i, ((L3547Hi i).toQ : ℝ) - ((L3547Cq i).toQ : ℝ) ≤ ((L3547Wq i).toQ : ℝ) := by
  intro i
  have h : (L3547Hi i).toQ - (L3547Cq i).toQ ≤ (L3547Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3547Ctx : NLCtx L3547Cert :=
  mkCtx L3547Cert L3547Hlo L3547Hhi L3547Hwlo L3547Hwhi

/-- **The packed terminal accepts `L3547`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3547Term : pCheckTerm L3547W L3547Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3547TermPos : ∀ x ∈ L3547Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3547Ctx) L3547W_le L3547W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3547Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3547Shape pshapes_len)
    L3547Shape hpos hfoldPS L3547Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3547Bank {x : Fin 6 → ℝ} (hx : x ∈ L3547Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3547TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3548 -/

def L3548Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L3548Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3548Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(48691 : Int), 19999⟩]
def L3548Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3548Cert : NLICert6 := mkRad2Cert L3548Lo L3548Hi L3548Cq L3548Wq

def L3548W : Fin 6 → PInt := rad2W L3548Cert

theorem L3548W_le : ∀ i, (L3548Cert.wq i).toQ ≤ (L3548W i).toQ := rad2W_le _

theorem L3548W_nonneg : ∀ i, 0 ≤ (L3548Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3548Wq i).toQ := by fin_cases i <;> norm_num [L3548Wq, QR.toQ]
  exact h

theorem L3548Shape : L3548Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3548Hlo : ∀ i, ((L3548Lo i).toQ : ℝ) ≤ ((L3548Cq i).toQ : ℝ) := by
  intro i
  have h : (L3548Lo i).toQ ≤ (L3548Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3548Hhi : ∀ i, ((L3548Cq i).toQ : ℝ) ≤ ((L3548Hi i).toQ : ℝ) := by
  intro i
  have h : (L3548Cq i).toQ ≤ (L3548Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3548Hwlo : ∀ i, ((L3548Cq i).toQ : ℝ) - ((L3548Lo i).toQ : ℝ) ≤ ((L3548Wq i).toQ : ℝ) := by
  intro i
  have h : (L3548Cq i).toQ - (L3548Lo i).toQ ≤ (L3548Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3548Hwhi : ∀ i, ((L3548Hi i).toQ : ℝ) - ((L3548Cq i).toQ : ℝ) ≤ ((L3548Wq i).toQ : ℝ) := by
  intro i
  have h : (L3548Hi i).toQ - (L3548Cq i).toQ ≤ (L3548Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3548Ctx : NLCtx L3548Cert :=
  mkCtx L3548Cert L3548Hlo L3548Hhi L3548Hwlo L3548Hwhi

/-- **The packed terminal accepts `L3548`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3548Term : pCheckTerm L3548W L3548Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3548TermPos : ∀ x ∈ L3548Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3548Ctx) L3548W_le L3548W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3548Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3548Shape pshapes_len)
    L3548Shape hpos hfoldPS L3548Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3548Bank {x : Fin 6 → ℝ} (hx : x ∈ L3548Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3548TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3549 -/

def L3549Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3549Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L3549Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(237661 : Int), 99999⟩]
def L3549Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3549Cert : NLICert6 := mkRad2Cert L3549Lo L3549Hi L3549Cq L3549Wq

def L3549W : Fin 6 → PInt := rad2W L3549Cert

theorem L3549W_le : ∀ i, (L3549Cert.wq i).toQ ≤ (L3549W i).toQ := rad2W_le _

theorem L3549W_nonneg : ∀ i, 0 ≤ (L3549Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3549Wq i).toQ := by fin_cases i <;> norm_num [L3549Wq, QR.toQ]
  exact h

theorem L3549Shape : L3549Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3549Hlo : ∀ i, ((L3549Lo i).toQ : ℝ) ≤ ((L3549Cq i).toQ : ℝ) := by
  intro i
  have h : (L3549Lo i).toQ ≤ (L3549Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3549Hhi : ∀ i, ((L3549Cq i).toQ : ℝ) ≤ ((L3549Hi i).toQ : ℝ) := by
  intro i
  have h : (L3549Cq i).toQ ≤ (L3549Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3549Hwlo : ∀ i, ((L3549Cq i).toQ : ℝ) - ((L3549Lo i).toQ : ℝ) ≤ ((L3549Wq i).toQ : ℝ) := by
  intro i
  have h : (L3549Cq i).toQ - (L3549Lo i).toQ ≤ (L3549Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3549Hwhi : ∀ i, ((L3549Hi i).toQ : ℝ) - ((L3549Cq i).toQ : ℝ) ≤ ((L3549Wq i).toQ : ℝ) := by
  intro i
  have h : (L3549Hi i).toQ - (L3549Cq i).toQ ≤ (L3549Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3549Ctx : NLCtx L3549Cert :=
  mkCtx L3549Cert L3549Hlo L3549Hhi L3549Hwlo L3549Hwhi

/-- **The packed terminal accepts `L3549`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3549Term : pCheckTerm L3549W L3549Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3549TermPos : ∀ x ∈ L3549Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3549Ctx) L3549W_le L3549W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3549Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3549Shape pshapes_len)
    L3549Shape hpos hfoldPS L3549Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3549Bank {x : Fin 6 → ℝ} (hx : x ∈ L3549Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3549TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3550 -/

def L3550Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L3550Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3550Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(48691 : Int), 19999⟩]
def L3550Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3550Cert : NLICert6 := mkRad2Cert L3550Lo L3550Hi L3550Cq L3550Wq

def L3550W : Fin 6 → PInt := rad2W L3550Cert

theorem L3550W_le : ∀ i, (L3550Cert.wq i).toQ ≤ (L3550W i).toQ := rad2W_le _

theorem L3550W_nonneg : ∀ i, 0 ≤ (L3550Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3550Wq i).toQ := by fin_cases i <;> norm_num [L3550Wq, QR.toQ]
  exact h

theorem L3550Shape : L3550Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3550Hlo : ∀ i, ((L3550Lo i).toQ : ℝ) ≤ ((L3550Cq i).toQ : ℝ) := by
  intro i
  have h : (L3550Lo i).toQ ≤ (L3550Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3550Hhi : ∀ i, ((L3550Cq i).toQ : ℝ) ≤ ((L3550Hi i).toQ : ℝ) := by
  intro i
  have h : (L3550Cq i).toQ ≤ (L3550Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3550Hwlo : ∀ i, ((L3550Cq i).toQ : ℝ) - ((L3550Lo i).toQ : ℝ) ≤ ((L3550Wq i).toQ : ℝ) := by
  intro i
  have h : (L3550Cq i).toQ - (L3550Lo i).toQ ≤ (L3550Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3550Hwhi : ∀ i, ((L3550Hi i).toQ : ℝ) - ((L3550Cq i).toQ : ℝ) ≤ ((L3550Wq i).toQ : ℝ) := by
  intro i
  have h : (L3550Hi i).toQ - (L3550Cq i).toQ ≤ (L3550Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3550Ctx : NLCtx L3550Cert :=
  mkCtx L3550Cert L3550Hlo L3550Hhi L3550Hwlo L3550Hwhi

/-- **The packed terminal accepts `L3550`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3550Term : pCheckTerm L3550W L3550Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3550TermPos : ∀ x ∈ L3550Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3550Ctx) L3550W_le L3550W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3550Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3550Shape pshapes_len)
    L3550Shape hpos hfoldPS L3550Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3550Bank {x : Fin 6 → ℝ} (hx : x ∈ L3550Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3550TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3551 -/

def L3551Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3551Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L3551Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(237661 : Int), 99999⟩]
def L3551Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3551Cert : NLICert6 := mkRad2Cert L3551Lo L3551Hi L3551Cq L3551Wq

def L3551W : Fin 6 → PInt := rad2W L3551Cert

theorem L3551W_le : ∀ i, (L3551Cert.wq i).toQ ≤ (L3551W i).toQ := rad2W_le _

theorem L3551W_nonneg : ∀ i, 0 ≤ (L3551Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3551Wq i).toQ := by fin_cases i <;> norm_num [L3551Wq, QR.toQ]
  exact h

theorem L3551Shape : L3551Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3551Hlo : ∀ i, ((L3551Lo i).toQ : ℝ) ≤ ((L3551Cq i).toQ : ℝ) := by
  intro i
  have h : (L3551Lo i).toQ ≤ (L3551Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3551Hhi : ∀ i, ((L3551Cq i).toQ : ℝ) ≤ ((L3551Hi i).toQ : ℝ) := by
  intro i
  have h : (L3551Cq i).toQ ≤ (L3551Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3551Hwlo : ∀ i, ((L3551Cq i).toQ : ℝ) - ((L3551Lo i).toQ : ℝ) ≤ ((L3551Wq i).toQ : ℝ) := by
  intro i
  have h : (L3551Cq i).toQ - (L3551Lo i).toQ ≤ (L3551Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3551Hwhi : ∀ i, ((L3551Hi i).toQ : ℝ) - ((L3551Cq i).toQ : ℝ) ≤ ((L3551Wq i).toQ : ℝ) := by
  intro i
  have h : (L3551Hi i).toQ - (L3551Cq i).toQ ≤ (L3551Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3551Ctx : NLCtx L3551Cert :=
  mkCtx L3551Cert L3551Hlo L3551Hhi L3551Hwlo L3551Hwhi

/-- **The packed terminal accepts `L3551`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3551Term : pCheckTerm L3551W L3551Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3551TermPos : ∀ x ∈ L3551Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3551Ctx) L3551W_le L3551W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3551Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3551Shape pshapes_len)
    L3551Shape hpos hfoldPS L3551Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3551Bank {x : Fin 6 → ℝ} (hx : x ∈ L3551Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3551TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
