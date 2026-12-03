/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_096 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1536 -/

def L1536Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1536Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1536Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1536Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1536Cert : NLICert6 := mkRad2Cert L1536Lo L1536Hi L1536Cq L1536Wq

def L1536W : Fin 6 → PInt := rad2W L1536Cert

theorem L1536W_le : ∀ i, (L1536Cert.wq i).toQ ≤ (L1536W i).toQ := rad2W_le _

theorem L1536W_nonneg : ∀ i, 0 ≤ (L1536Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1536Wq i).toQ := by fin_cases i <;> norm_num [L1536Wq, QR.toQ]
  exact h

theorem L1536Shape : L1536Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1536Hlo : ∀ i, ((L1536Lo i).toQ : ℝ) ≤ ((L1536Cq i).toQ : ℝ) := by
  intro i
  have h : (L1536Lo i).toQ ≤ (L1536Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1536Hhi : ∀ i, ((L1536Cq i).toQ : ℝ) ≤ ((L1536Hi i).toQ : ℝ) := by
  intro i
  have h : (L1536Cq i).toQ ≤ (L1536Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1536Hwlo : ∀ i, ((L1536Cq i).toQ : ℝ) - ((L1536Lo i).toQ : ℝ) ≤ ((L1536Wq i).toQ : ℝ) := by
  intro i
  have h : (L1536Cq i).toQ - (L1536Lo i).toQ ≤ (L1536Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1536Hwhi : ∀ i, ((L1536Hi i).toQ : ℝ) - ((L1536Cq i).toQ : ℝ) ≤ ((L1536Wq i).toQ : ℝ) := by
  intro i
  have h : (L1536Hi i).toQ - (L1536Cq i).toQ ≤ (L1536Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1536Ctx : NLCtx L1536Cert :=
  mkCtx L1536Cert L1536Hlo L1536Hhi L1536Hwlo L1536Hwhi

/-- **The packed terminal accepts `L1536`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1536Term : pCheckTerm L1536W L1536Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1536TermPos : ∀ x ∈ L1536Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1536Ctx) L1536W_le L1536W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1536Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1536Shape pshapes_len)
    L1536Shape hpos hfoldPS L1536Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1536Bank {x : Fin 6 → ℝ} (hx : x ∈ L1536Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1536TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1537 -/

def L1537Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1537Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1537Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1537Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1537Cert : NLICert6 := mkRad2Cert L1537Lo L1537Hi L1537Cq L1537Wq

def L1537W : Fin 6 → PInt := rad2W L1537Cert

theorem L1537W_le : ∀ i, (L1537Cert.wq i).toQ ≤ (L1537W i).toQ := rad2W_le _

theorem L1537W_nonneg : ∀ i, 0 ≤ (L1537Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1537Wq i).toQ := by fin_cases i <;> norm_num [L1537Wq, QR.toQ]
  exact h

theorem L1537Shape : L1537Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1537Hlo : ∀ i, ((L1537Lo i).toQ : ℝ) ≤ ((L1537Cq i).toQ : ℝ) := by
  intro i
  have h : (L1537Lo i).toQ ≤ (L1537Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1537Hhi : ∀ i, ((L1537Cq i).toQ : ℝ) ≤ ((L1537Hi i).toQ : ℝ) := by
  intro i
  have h : (L1537Cq i).toQ ≤ (L1537Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1537Hwlo : ∀ i, ((L1537Cq i).toQ : ℝ) - ((L1537Lo i).toQ : ℝ) ≤ ((L1537Wq i).toQ : ℝ) := by
  intro i
  have h : (L1537Cq i).toQ - (L1537Lo i).toQ ≤ (L1537Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1537Hwhi : ∀ i, ((L1537Hi i).toQ : ℝ) - ((L1537Cq i).toQ : ℝ) ≤ ((L1537Wq i).toQ : ℝ) := by
  intro i
  have h : (L1537Hi i).toQ - (L1537Cq i).toQ ≤ (L1537Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1537Ctx : NLCtx L1537Cert :=
  mkCtx L1537Cert L1537Hlo L1537Hhi L1537Hwlo L1537Hwhi

/-- **The packed terminal accepts `L1537`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1537Term : pCheckTerm L1537W L1537Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1537TermPos : ∀ x ∈ L1537Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1537Ctx) L1537W_le L1537W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1537Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1537Shape pshapes_len)
    L1537Shape hpos hfoldPS L1537Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1537Bank {x : Fin 6 → ℝ} (hx : x ∈ L1537Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1537TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1538 -/

def L1538Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1538Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1538Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1538Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1538Cert : NLICert6 := mkRad2Cert L1538Lo L1538Hi L1538Cq L1538Wq

def L1538W : Fin 6 → PInt := rad2W L1538Cert

theorem L1538W_le : ∀ i, (L1538Cert.wq i).toQ ≤ (L1538W i).toQ := rad2W_le _

theorem L1538W_nonneg : ∀ i, 0 ≤ (L1538Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1538Wq i).toQ := by fin_cases i <;> norm_num [L1538Wq, QR.toQ]
  exact h

theorem L1538Shape : L1538Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1538Hlo : ∀ i, ((L1538Lo i).toQ : ℝ) ≤ ((L1538Cq i).toQ : ℝ) := by
  intro i
  have h : (L1538Lo i).toQ ≤ (L1538Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1538Hhi : ∀ i, ((L1538Cq i).toQ : ℝ) ≤ ((L1538Hi i).toQ : ℝ) := by
  intro i
  have h : (L1538Cq i).toQ ≤ (L1538Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1538Hwlo : ∀ i, ((L1538Cq i).toQ : ℝ) - ((L1538Lo i).toQ : ℝ) ≤ ((L1538Wq i).toQ : ℝ) := by
  intro i
  have h : (L1538Cq i).toQ - (L1538Lo i).toQ ≤ (L1538Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1538Hwhi : ∀ i, ((L1538Hi i).toQ : ℝ) - ((L1538Cq i).toQ : ℝ) ≤ ((L1538Wq i).toQ : ℝ) := by
  intro i
  have h : (L1538Hi i).toQ - (L1538Cq i).toQ ≤ (L1538Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1538Ctx : NLCtx L1538Cert :=
  mkCtx L1538Cert L1538Hlo L1538Hhi L1538Hwlo L1538Hwhi

/-- **The packed terminal accepts `L1538`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1538Term : pCheckTerm L1538W L1538Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1538TermPos : ∀ x ∈ L1538Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1538Ctx) L1538W_le L1538W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1538Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1538Shape pshapes_len)
    L1538Shape hpos hfoldPS L1538Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1538Bank {x : Fin 6 → ℝ} (hx : x ∈ L1538Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1538TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1539 -/

def L1539Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1539Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1539Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1539Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1539Cert : NLICert6 := mkRad2Cert L1539Lo L1539Hi L1539Cq L1539Wq

def L1539W : Fin 6 → PInt := rad2W L1539Cert

theorem L1539W_le : ∀ i, (L1539Cert.wq i).toQ ≤ (L1539W i).toQ := rad2W_le _

theorem L1539W_nonneg : ∀ i, 0 ≤ (L1539Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1539Wq i).toQ := by fin_cases i <;> norm_num [L1539Wq, QR.toQ]
  exact h

theorem L1539Shape : L1539Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1539Hlo : ∀ i, ((L1539Lo i).toQ : ℝ) ≤ ((L1539Cq i).toQ : ℝ) := by
  intro i
  have h : (L1539Lo i).toQ ≤ (L1539Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1539Hhi : ∀ i, ((L1539Cq i).toQ : ℝ) ≤ ((L1539Hi i).toQ : ℝ) := by
  intro i
  have h : (L1539Cq i).toQ ≤ (L1539Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1539Hwlo : ∀ i, ((L1539Cq i).toQ : ℝ) - ((L1539Lo i).toQ : ℝ) ≤ ((L1539Wq i).toQ : ℝ) := by
  intro i
  have h : (L1539Cq i).toQ - (L1539Lo i).toQ ≤ (L1539Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1539Hwhi : ∀ i, ((L1539Hi i).toQ : ℝ) - ((L1539Cq i).toQ : ℝ) ≤ ((L1539Wq i).toQ : ℝ) := by
  intro i
  have h : (L1539Hi i).toQ - (L1539Cq i).toQ ≤ (L1539Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1539Ctx : NLCtx L1539Cert :=
  mkCtx L1539Cert L1539Hlo L1539Hhi L1539Hwlo L1539Hwhi

/-- **The packed terminal accepts `L1539`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1539Term : pCheckTerm L1539W L1539Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1539TermPos : ∀ x ∈ L1539Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1539Ctx) L1539W_le L1539W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1539Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1539Shape pshapes_len)
    L1539Shape hpos hfoldPS L1539Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1539Bank {x : Fin 6 → ℝ} (hx : x ∈ L1539Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1539TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1540 -/

def L1540Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1540Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1540Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1540Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1540Cert : NLICert6 := mkRad2Cert L1540Lo L1540Hi L1540Cq L1540Wq

def L1540W : Fin 6 → PInt := rad2W L1540Cert

theorem L1540W_le : ∀ i, (L1540Cert.wq i).toQ ≤ (L1540W i).toQ := rad2W_le _

theorem L1540W_nonneg : ∀ i, 0 ≤ (L1540Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1540Wq i).toQ := by fin_cases i <;> norm_num [L1540Wq, QR.toQ]
  exact h

theorem L1540Shape : L1540Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1540Hlo : ∀ i, ((L1540Lo i).toQ : ℝ) ≤ ((L1540Cq i).toQ : ℝ) := by
  intro i
  have h : (L1540Lo i).toQ ≤ (L1540Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1540Hhi : ∀ i, ((L1540Cq i).toQ : ℝ) ≤ ((L1540Hi i).toQ : ℝ) := by
  intro i
  have h : (L1540Cq i).toQ ≤ (L1540Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1540Hwlo : ∀ i, ((L1540Cq i).toQ : ℝ) - ((L1540Lo i).toQ : ℝ) ≤ ((L1540Wq i).toQ : ℝ) := by
  intro i
  have h : (L1540Cq i).toQ - (L1540Lo i).toQ ≤ (L1540Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1540Hwhi : ∀ i, ((L1540Hi i).toQ : ℝ) - ((L1540Cq i).toQ : ℝ) ≤ ((L1540Wq i).toQ : ℝ) := by
  intro i
  have h : (L1540Hi i).toQ - (L1540Cq i).toQ ≤ (L1540Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1540Ctx : NLCtx L1540Cert :=
  mkCtx L1540Cert L1540Hlo L1540Hhi L1540Hwlo L1540Hwhi

/-- **The packed terminal accepts `L1540`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1540Term : pCheckTerm L1540W L1540Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1540TermPos : ∀ x ∈ L1540Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1540Ctx) L1540W_le L1540W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1540Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1540Shape pshapes_len)
    L1540Shape hpos hfoldPS L1540Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1540Bank {x : Fin 6 → ℝ} (hx : x ∈ L1540Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1540TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1541 -/

def L1541Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1541Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1541Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1541Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1541Cert : NLICert6 := mkRad2Cert L1541Lo L1541Hi L1541Cq L1541Wq

def L1541W : Fin 6 → PInt := rad2W L1541Cert

theorem L1541W_le : ∀ i, (L1541Cert.wq i).toQ ≤ (L1541W i).toQ := rad2W_le _

theorem L1541W_nonneg : ∀ i, 0 ≤ (L1541Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1541Wq i).toQ := by fin_cases i <;> norm_num [L1541Wq, QR.toQ]
  exact h

theorem L1541Shape : L1541Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1541Hlo : ∀ i, ((L1541Lo i).toQ : ℝ) ≤ ((L1541Cq i).toQ : ℝ) := by
  intro i
  have h : (L1541Lo i).toQ ≤ (L1541Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1541Hhi : ∀ i, ((L1541Cq i).toQ : ℝ) ≤ ((L1541Hi i).toQ : ℝ) := by
  intro i
  have h : (L1541Cq i).toQ ≤ (L1541Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1541Hwlo : ∀ i, ((L1541Cq i).toQ : ℝ) - ((L1541Lo i).toQ : ℝ) ≤ ((L1541Wq i).toQ : ℝ) := by
  intro i
  have h : (L1541Cq i).toQ - (L1541Lo i).toQ ≤ (L1541Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1541Hwhi : ∀ i, ((L1541Hi i).toQ : ℝ) - ((L1541Cq i).toQ : ℝ) ≤ ((L1541Wq i).toQ : ℝ) := by
  intro i
  have h : (L1541Hi i).toQ - (L1541Cq i).toQ ≤ (L1541Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1541Ctx : NLCtx L1541Cert :=
  mkCtx L1541Cert L1541Hlo L1541Hhi L1541Hwlo L1541Hwhi

/-- **The packed terminal accepts `L1541`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1541Term : pCheckTerm L1541W L1541Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1541TermPos : ∀ x ∈ L1541Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1541Ctx) L1541W_le L1541W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1541Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1541Shape pshapes_len)
    L1541Shape hpos hfoldPS L1541Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1541Bank {x : Fin 6 → ℝ} (hx : x ∈ L1541Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1541TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1542 -/

def L1542Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1542Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1542Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1542Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1542Cert : NLICert6 := mkRad2Cert L1542Lo L1542Hi L1542Cq L1542Wq

def L1542W : Fin 6 → PInt := rad2W L1542Cert

theorem L1542W_le : ∀ i, (L1542Cert.wq i).toQ ≤ (L1542W i).toQ := rad2W_le _

theorem L1542W_nonneg : ∀ i, 0 ≤ (L1542Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1542Wq i).toQ := by fin_cases i <;> norm_num [L1542Wq, QR.toQ]
  exact h

theorem L1542Shape : L1542Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1542Hlo : ∀ i, ((L1542Lo i).toQ : ℝ) ≤ ((L1542Cq i).toQ : ℝ) := by
  intro i
  have h : (L1542Lo i).toQ ≤ (L1542Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1542Hhi : ∀ i, ((L1542Cq i).toQ : ℝ) ≤ ((L1542Hi i).toQ : ℝ) := by
  intro i
  have h : (L1542Cq i).toQ ≤ (L1542Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1542Hwlo : ∀ i, ((L1542Cq i).toQ : ℝ) - ((L1542Lo i).toQ : ℝ) ≤ ((L1542Wq i).toQ : ℝ) := by
  intro i
  have h : (L1542Cq i).toQ - (L1542Lo i).toQ ≤ (L1542Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1542Hwhi : ∀ i, ((L1542Hi i).toQ : ℝ) - ((L1542Cq i).toQ : ℝ) ≤ ((L1542Wq i).toQ : ℝ) := by
  intro i
  have h : (L1542Hi i).toQ - (L1542Cq i).toQ ≤ (L1542Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1542Ctx : NLCtx L1542Cert :=
  mkCtx L1542Cert L1542Hlo L1542Hhi L1542Hwlo L1542Hwhi

/-- **The packed terminal accepts `L1542`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1542Term : pCheckTerm L1542W L1542Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1542TermPos : ∀ x ∈ L1542Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1542Ctx) L1542W_le L1542W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1542Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1542Shape pshapes_len)
    L1542Shape hpos hfoldPS L1542Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1542Bank {x : Fin 6 → ℝ} (hx : x ∈ L1542Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1542TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1543 -/

def L1543Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1543Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1543Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1543Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1543Cert : NLICert6 := mkRad2Cert L1543Lo L1543Hi L1543Cq L1543Wq

def L1543W : Fin 6 → PInt := rad2W L1543Cert

theorem L1543W_le : ∀ i, (L1543Cert.wq i).toQ ≤ (L1543W i).toQ := rad2W_le _

theorem L1543W_nonneg : ∀ i, 0 ≤ (L1543Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1543Wq i).toQ := by fin_cases i <;> norm_num [L1543Wq, QR.toQ]
  exact h

theorem L1543Shape : L1543Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1543Hlo : ∀ i, ((L1543Lo i).toQ : ℝ) ≤ ((L1543Cq i).toQ : ℝ) := by
  intro i
  have h : (L1543Lo i).toQ ≤ (L1543Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1543Hhi : ∀ i, ((L1543Cq i).toQ : ℝ) ≤ ((L1543Hi i).toQ : ℝ) := by
  intro i
  have h : (L1543Cq i).toQ ≤ (L1543Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1543Hwlo : ∀ i, ((L1543Cq i).toQ : ℝ) - ((L1543Lo i).toQ : ℝ) ≤ ((L1543Wq i).toQ : ℝ) := by
  intro i
  have h : (L1543Cq i).toQ - (L1543Lo i).toQ ≤ (L1543Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1543Hwhi : ∀ i, ((L1543Hi i).toQ : ℝ) - ((L1543Cq i).toQ : ℝ) ≤ ((L1543Wq i).toQ : ℝ) := by
  intro i
  have h : (L1543Hi i).toQ - (L1543Cq i).toQ ≤ (L1543Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1543Ctx : NLCtx L1543Cert :=
  mkCtx L1543Cert L1543Hlo L1543Hhi L1543Hwlo L1543Hwhi

/-- **The packed terminal accepts `L1543`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1543Term : pCheckTerm L1543W L1543Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1543TermPos : ∀ x ∈ L1543Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1543Ctx) L1543W_le L1543W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1543Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1543Shape pshapes_len)
    L1543Shape hpos hfoldPS L1543Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1543Bank {x : Fin 6 → ℝ} (hx : x ∈ L1543Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1543TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1544 -/

def L1544Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1544Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1544Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1544Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1544Cert : NLICert6 := mkRad2Cert L1544Lo L1544Hi L1544Cq L1544Wq

def L1544W : Fin 6 → PInt := rad2W L1544Cert

theorem L1544W_le : ∀ i, (L1544Cert.wq i).toQ ≤ (L1544W i).toQ := rad2W_le _

theorem L1544W_nonneg : ∀ i, 0 ≤ (L1544Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1544Wq i).toQ := by fin_cases i <;> norm_num [L1544Wq, QR.toQ]
  exact h

theorem L1544Shape : L1544Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1544Hlo : ∀ i, ((L1544Lo i).toQ : ℝ) ≤ ((L1544Cq i).toQ : ℝ) := by
  intro i
  have h : (L1544Lo i).toQ ≤ (L1544Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1544Hhi : ∀ i, ((L1544Cq i).toQ : ℝ) ≤ ((L1544Hi i).toQ : ℝ) := by
  intro i
  have h : (L1544Cq i).toQ ≤ (L1544Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1544Hwlo : ∀ i, ((L1544Cq i).toQ : ℝ) - ((L1544Lo i).toQ : ℝ) ≤ ((L1544Wq i).toQ : ℝ) := by
  intro i
  have h : (L1544Cq i).toQ - (L1544Lo i).toQ ≤ (L1544Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1544Hwhi : ∀ i, ((L1544Hi i).toQ : ℝ) - ((L1544Cq i).toQ : ℝ) ≤ ((L1544Wq i).toQ : ℝ) := by
  intro i
  have h : (L1544Hi i).toQ - (L1544Cq i).toQ ≤ (L1544Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1544Ctx : NLCtx L1544Cert :=
  mkCtx L1544Cert L1544Hlo L1544Hhi L1544Hwlo L1544Hwhi

/-- **The packed terminal accepts `L1544`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1544Term : pCheckTerm L1544W L1544Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1544TermPos : ∀ x ∈ L1544Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1544Ctx) L1544W_le L1544W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1544Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1544Shape pshapes_len)
    L1544Shape hpos hfoldPS L1544Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1544Bank {x : Fin 6 → ℝ} (hx : x ∈ L1544Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1544TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1545 -/

def L1545Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1545Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1545Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1545Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1545Cert : NLICert6 := mkRad2Cert L1545Lo L1545Hi L1545Cq L1545Wq

def L1545W : Fin 6 → PInt := rad2W L1545Cert

theorem L1545W_le : ∀ i, (L1545Cert.wq i).toQ ≤ (L1545W i).toQ := rad2W_le _

theorem L1545W_nonneg : ∀ i, 0 ≤ (L1545Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1545Wq i).toQ := by fin_cases i <;> norm_num [L1545Wq, QR.toQ]
  exact h

theorem L1545Shape : L1545Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1545Hlo : ∀ i, ((L1545Lo i).toQ : ℝ) ≤ ((L1545Cq i).toQ : ℝ) := by
  intro i
  have h : (L1545Lo i).toQ ≤ (L1545Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1545Hhi : ∀ i, ((L1545Cq i).toQ : ℝ) ≤ ((L1545Hi i).toQ : ℝ) := by
  intro i
  have h : (L1545Cq i).toQ ≤ (L1545Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1545Hwlo : ∀ i, ((L1545Cq i).toQ : ℝ) - ((L1545Lo i).toQ : ℝ) ≤ ((L1545Wq i).toQ : ℝ) := by
  intro i
  have h : (L1545Cq i).toQ - (L1545Lo i).toQ ≤ (L1545Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1545Hwhi : ∀ i, ((L1545Hi i).toQ : ℝ) - ((L1545Cq i).toQ : ℝ) ≤ ((L1545Wq i).toQ : ℝ) := by
  intro i
  have h : (L1545Hi i).toQ - (L1545Cq i).toQ ≤ (L1545Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1545Ctx : NLCtx L1545Cert :=
  mkCtx L1545Cert L1545Hlo L1545Hhi L1545Hwlo L1545Hwhi

/-- **The packed terminal accepts `L1545`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1545Term : pCheckTerm L1545W L1545Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1545TermPos : ∀ x ∈ L1545Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1545Ctx) L1545W_le L1545W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1545Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1545Shape pshapes_len)
    L1545Shape hpos hfoldPS L1545Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1545Bank {x : Fin 6 → ℝ} (hx : x ∈ L1545Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1545TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1546 -/

def L1546Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1546Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1546Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1546Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1546Cert : NLICert6 := mkRad2Cert L1546Lo L1546Hi L1546Cq L1546Wq

def L1546W : Fin 6 → PInt := rad2W L1546Cert

theorem L1546W_le : ∀ i, (L1546Cert.wq i).toQ ≤ (L1546W i).toQ := rad2W_le _

theorem L1546W_nonneg : ∀ i, 0 ≤ (L1546Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1546Wq i).toQ := by fin_cases i <;> norm_num [L1546Wq, QR.toQ]
  exact h

theorem L1546Shape : L1546Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1546Hlo : ∀ i, ((L1546Lo i).toQ : ℝ) ≤ ((L1546Cq i).toQ : ℝ) := by
  intro i
  have h : (L1546Lo i).toQ ≤ (L1546Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1546Hhi : ∀ i, ((L1546Cq i).toQ : ℝ) ≤ ((L1546Hi i).toQ : ℝ) := by
  intro i
  have h : (L1546Cq i).toQ ≤ (L1546Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1546Hwlo : ∀ i, ((L1546Cq i).toQ : ℝ) - ((L1546Lo i).toQ : ℝ) ≤ ((L1546Wq i).toQ : ℝ) := by
  intro i
  have h : (L1546Cq i).toQ - (L1546Lo i).toQ ≤ (L1546Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1546Hwhi : ∀ i, ((L1546Hi i).toQ : ℝ) - ((L1546Cq i).toQ : ℝ) ≤ ((L1546Wq i).toQ : ℝ) := by
  intro i
  have h : (L1546Hi i).toQ - (L1546Cq i).toQ ≤ (L1546Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1546Ctx : NLCtx L1546Cert :=
  mkCtx L1546Cert L1546Hlo L1546Hhi L1546Hwlo L1546Hwhi

/-- **The packed terminal accepts `L1546`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1546Term : pCheckTerm L1546W L1546Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1546TermPos : ∀ x ∈ L1546Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1546Ctx) L1546W_le L1546W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1546Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1546Shape pshapes_len)
    L1546Shape hpos hfoldPS L1546Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1546Bank {x : Fin 6 → ℝ} (hx : x ∈ L1546Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1546TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1547 -/

def L1547Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1547Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1547Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1547Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1547Cert : NLICert6 := mkRad2Cert L1547Lo L1547Hi L1547Cq L1547Wq

def L1547W : Fin 6 → PInt := rad2W L1547Cert

theorem L1547W_le : ∀ i, (L1547Cert.wq i).toQ ≤ (L1547W i).toQ := rad2W_le _

theorem L1547W_nonneg : ∀ i, 0 ≤ (L1547Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1547Wq i).toQ := by fin_cases i <;> norm_num [L1547Wq, QR.toQ]
  exact h

theorem L1547Shape : L1547Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1547Hlo : ∀ i, ((L1547Lo i).toQ : ℝ) ≤ ((L1547Cq i).toQ : ℝ) := by
  intro i
  have h : (L1547Lo i).toQ ≤ (L1547Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1547Hhi : ∀ i, ((L1547Cq i).toQ : ℝ) ≤ ((L1547Hi i).toQ : ℝ) := by
  intro i
  have h : (L1547Cq i).toQ ≤ (L1547Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1547Hwlo : ∀ i, ((L1547Cq i).toQ : ℝ) - ((L1547Lo i).toQ : ℝ) ≤ ((L1547Wq i).toQ : ℝ) := by
  intro i
  have h : (L1547Cq i).toQ - (L1547Lo i).toQ ≤ (L1547Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1547Hwhi : ∀ i, ((L1547Hi i).toQ : ℝ) - ((L1547Cq i).toQ : ℝ) ≤ ((L1547Wq i).toQ : ℝ) := by
  intro i
  have h : (L1547Hi i).toQ - (L1547Cq i).toQ ≤ (L1547Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1547Ctx : NLCtx L1547Cert :=
  mkCtx L1547Cert L1547Hlo L1547Hhi L1547Hwlo L1547Hwhi

/-- **The packed terminal accepts `L1547`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1547Term : pCheckTerm L1547W L1547Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1547TermPos : ∀ x ∈ L1547Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1547Ctx) L1547W_le L1547W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1547Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1547Shape pshapes_len)
    L1547Shape hpos hfoldPS L1547Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1547Bank {x : Fin 6 → ℝ} (hx : x ∈ L1547Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1547TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1548 -/

def L1548Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1548Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1548Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1548Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1548Cert : NLICert6 := mkRad2Cert L1548Lo L1548Hi L1548Cq L1548Wq

def L1548W : Fin 6 → PInt := rad2W L1548Cert

theorem L1548W_le : ∀ i, (L1548Cert.wq i).toQ ≤ (L1548W i).toQ := rad2W_le _

theorem L1548W_nonneg : ∀ i, 0 ≤ (L1548Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1548Wq i).toQ := by fin_cases i <;> norm_num [L1548Wq, QR.toQ]
  exact h

theorem L1548Shape : L1548Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1548Hlo : ∀ i, ((L1548Lo i).toQ : ℝ) ≤ ((L1548Cq i).toQ : ℝ) := by
  intro i
  have h : (L1548Lo i).toQ ≤ (L1548Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1548Hhi : ∀ i, ((L1548Cq i).toQ : ℝ) ≤ ((L1548Hi i).toQ : ℝ) := by
  intro i
  have h : (L1548Cq i).toQ ≤ (L1548Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1548Hwlo : ∀ i, ((L1548Cq i).toQ : ℝ) - ((L1548Lo i).toQ : ℝ) ≤ ((L1548Wq i).toQ : ℝ) := by
  intro i
  have h : (L1548Cq i).toQ - (L1548Lo i).toQ ≤ (L1548Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1548Hwhi : ∀ i, ((L1548Hi i).toQ : ℝ) - ((L1548Cq i).toQ : ℝ) ≤ ((L1548Wq i).toQ : ℝ) := by
  intro i
  have h : (L1548Hi i).toQ - (L1548Cq i).toQ ≤ (L1548Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1548Ctx : NLCtx L1548Cert :=
  mkCtx L1548Cert L1548Hlo L1548Hhi L1548Hwlo L1548Hwhi

/-- **The packed terminal accepts `L1548`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1548Term : pCheckTerm L1548W L1548Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1548TermPos : ∀ x ∈ L1548Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1548Ctx) L1548W_le L1548W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1548Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1548Shape pshapes_len)
    L1548Shape hpos hfoldPS L1548Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1548Bank {x : Fin 6 → ℝ} (hx : x ∈ L1548Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1548TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1549 -/

def L1549Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1549Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1549Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1549Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1549Cert : NLICert6 := mkRad2Cert L1549Lo L1549Hi L1549Cq L1549Wq

def L1549W : Fin 6 → PInt := rad2W L1549Cert

theorem L1549W_le : ∀ i, (L1549Cert.wq i).toQ ≤ (L1549W i).toQ := rad2W_le _

theorem L1549W_nonneg : ∀ i, 0 ≤ (L1549Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1549Wq i).toQ := by fin_cases i <;> norm_num [L1549Wq, QR.toQ]
  exact h

theorem L1549Shape : L1549Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1549Hlo : ∀ i, ((L1549Lo i).toQ : ℝ) ≤ ((L1549Cq i).toQ : ℝ) := by
  intro i
  have h : (L1549Lo i).toQ ≤ (L1549Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1549Hhi : ∀ i, ((L1549Cq i).toQ : ℝ) ≤ ((L1549Hi i).toQ : ℝ) := by
  intro i
  have h : (L1549Cq i).toQ ≤ (L1549Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1549Hwlo : ∀ i, ((L1549Cq i).toQ : ℝ) - ((L1549Lo i).toQ : ℝ) ≤ ((L1549Wq i).toQ : ℝ) := by
  intro i
  have h : (L1549Cq i).toQ - (L1549Lo i).toQ ≤ (L1549Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1549Hwhi : ∀ i, ((L1549Hi i).toQ : ℝ) - ((L1549Cq i).toQ : ℝ) ≤ ((L1549Wq i).toQ : ℝ) := by
  intro i
  have h : (L1549Hi i).toQ - (L1549Cq i).toQ ≤ (L1549Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1549Ctx : NLCtx L1549Cert :=
  mkCtx L1549Cert L1549Hlo L1549Hhi L1549Hwlo L1549Hwhi

/-- **The packed terminal accepts `L1549`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1549Term : pCheckTerm L1549W L1549Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1549TermPos : ∀ x ∈ L1549Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1549Ctx) L1549W_le L1549W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1549Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1549Shape pshapes_len)
    L1549Shape hpos hfoldPS L1549Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1549Bank {x : Fin 6 → ℝ} (hx : x ∈ L1549Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1549TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1550 -/

def L1550Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1550Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1550Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1550Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1550Cert : NLICert6 := mkRad2Cert L1550Lo L1550Hi L1550Cq L1550Wq

def L1550W : Fin 6 → PInt := rad2W L1550Cert

theorem L1550W_le : ∀ i, (L1550Cert.wq i).toQ ≤ (L1550W i).toQ := rad2W_le _

theorem L1550W_nonneg : ∀ i, 0 ≤ (L1550Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1550Wq i).toQ := by fin_cases i <;> norm_num [L1550Wq, QR.toQ]
  exact h

theorem L1550Shape : L1550Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1550Hlo : ∀ i, ((L1550Lo i).toQ : ℝ) ≤ ((L1550Cq i).toQ : ℝ) := by
  intro i
  have h : (L1550Lo i).toQ ≤ (L1550Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1550Hhi : ∀ i, ((L1550Cq i).toQ : ℝ) ≤ ((L1550Hi i).toQ : ℝ) := by
  intro i
  have h : (L1550Cq i).toQ ≤ (L1550Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1550Hwlo : ∀ i, ((L1550Cq i).toQ : ℝ) - ((L1550Lo i).toQ : ℝ) ≤ ((L1550Wq i).toQ : ℝ) := by
  intro i
  have h : (L1550Cq i).toQ - (L1550Lo i).toQ ≤ (L1550Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1550Hwhi : ∀ i, ((L1550Hi i).toQ : ℝ) - ((L1550Cq i).toQ : ℝ) ≤ ((L1550Wq i).toQ : ℝ) := by
  intro i
  have h : (L1550Hi i).toQ - (L1550Cq i).toQ ≤ (L1550Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1550Ctx : NLCtx L1550Cert :=
  mkCtx L1550Cert L1550Hlo L1550Hhi L1550Hwlo L1550Hwhi

/-- **The packed terminal accepts `L1550`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1550Term : pCheckTerm L1550W L1550Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1550TermPos : ∀ x ∈ L1550Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1550Ctx) L1550W_le L1550W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1550Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1550Shape pshapes_len)
    L1550Shape hpos hfoldPS L1550Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1550Bank {x : Fin 6 → ℝ} (hx : x ∈ L1550Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1550TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1551 -/

def L1551Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1551Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1551Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1551Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1551Cert : NLICert6 := mkRad2Cert L1551Lo L1551Hi L1551Cq L1551Wq

def L1551W : Fin 6 → PInt := rad2W L1551Cert

theorem L1551W_le : ∀ i, (L1551Cert.wq i).toQ ≤ (L1551W i).toQ := rad2W_le _

theorem L1551W_nonneg : ∀ i, 0 ≤ (L1551Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1551Wq i).toQ := by fin_cases i <;> norm_num [L1551Wq, QR.toQ]
  exact h

theorem L1551Shape : L1551Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1551Hlo : ∀ i, ((L1551Lo i).toQ : ℝ) ≤ ((L1551Cq i).toQ : ℝ) := by
  intro i
  have h : (L1551Lo i).toQ ≤ (L1551Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1551Hhi : ∀ i, ((L1551Cq i).toQ : ℝ) ≤ ((L1551Hi i).toQ : ℝ) := by
  intro i
  have h : (L1551Cq i).toQ ≤ (L1551Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1551Hwlo : ∀ i, ((L1551Cq i).toQ : ℝ) - ((L1551Lo i).toQ : ℝ) ≤ ((L1551Wq i).toQ : ℝ) := by
  intro i
  have h : (L1551Cq i).toQ - (L1551Lo i).toQ ≤ (L1551Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1551Hwhi : ∀ i, ((L1551Hi i).toQ : ℝ) - ((L1551Cq i).toQ : ℝ) ≤ ((L1551Wq i).toQ : ℝ) := by
  intro i
  have h : (L1551Hi i).toQ - (L1551Cq i).toQ ≤ (L1551Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1551Ctx : NLCtx L1551Cert :=
  mkCtx L1551Cert L1551Hlo L1551Hhi L1551Hwlo L1551Hwhi

/-- **The packed terminal accepts `L1551`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1551Term : pCheckTerm L1551W L1551Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1551TermPos : ∀ x ∈ L1551Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1551Ctx) L1551W_le L1551W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1551Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1551Shape pshapes_len)
    L1551Shape hpos hfoldPS L1551Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1551Bank {x : Fin 6 → ℝ} (hx : x ∈ L1551Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1551TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
