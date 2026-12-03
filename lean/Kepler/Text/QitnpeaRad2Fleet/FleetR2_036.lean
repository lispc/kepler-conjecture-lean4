/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_036 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0576 -/

def L0576Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0576Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0576Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0576Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0576Cert : NLICert6 := mkRad2Cert L0576Lo L0576Hi L0576Cq L0576Wq

def L0576W : Fin 6 → PInt := rad2W L0576Cert

theorem L0576W_le : ∀ i, (L0576Cert.wq i).toQ ≤ (L0576W i).toQ := rad2W_le _

theorem L0576W_nonneg : ∀ i, 0 ≤ (L0576Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0576Wq i).toQ := by fin_cases i <;> norm_num [L0576Wq, QR.toQ]
  exact h

theorem L0576Shape : L0576Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0576Hlo : ∀ i, ((L0576Lo i).toQ : ℝ) ≤ ((L0576Cq i).toQ : ℝ) := by
  intro i
  have h : (L0576Lo i).toQ ≤ (L0576Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0576Hhi : ∀ i, ((L0576Cq i).toQ : ℝ) ≤ ((L0576Hi i).toQ : ℝ) := by
  intro i
  have h : (L0576Cq i).toQ ≤ (L0576Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0576Hwlo : ∀ i, ((L0576Cq i).toQ : ℝ) - ((L0576Lo i).toQ : ℝ) ≤ ((L0576Wq i).toQ : ℝ) := by
  intro i
  have h : (L0576Cq i).toQ - (L0576Lo i).toQ ≤ (L0576Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0576Hwhi : ∀ i, ((L0576Hi i).toQ : ℝ) - ((L0576Cq i).toQ : ℝ) ≤ ((L0576Wq i).toQ : ℝ) := by
  intro i
  have h : (L0576Hi i).toQ - (L0576Cq i).toQ ≤ (L0576Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0576Ctx : NLCtx L0576Cert :=
  mkCtx L0576Cert L0576Hlo L0576Hhi L0576Hwlo L0576Hwhi

/-- **The packed terminal accepts `L0576`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0576Term : pCheckTerm L0576W L0576Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0576TermPos : ∀ x ∈ L0576Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0576Ctx) L0576W_le L0576W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0576Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0576Shape pshapes_len)
    L0576Shape hpos hfoldPS L0576Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0576Bank {x : Fin 6 → ℝ} (hx : x ∈ L0576Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0576TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0577 -/

def L0577Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0577Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0577Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0577Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0577Cert : NLICert6 := mkRad2Cert L0577Lo L0577Hi L0577Cq L0577Wq

def L0577W : Fin 6 → PInt := rad2W L0577Cert

theorem L0577W_le : ∀ i, (L0577Cert.wq i).toQ ≤ (L0577W i).toQ := rad2W_le _

theorem L0577W_nonneg : ∀ i, 0 ≤ (L0577Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0577Wq i).toQ := by fin_cases i <;> norm_num [L0577Wq, QR.toQ]
  exact h

theorem L0577Shape : L0577Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0577Hlo : ∀ i, ((L0577Lo i).toQ : ℝ) ≤ ((L0577Cq i).toQ : ℝ) := by
  intro i
  have h : (L0577Lo i).toQ ≤ (L0577Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0577Hhi : ∀ i, ((L0577Cq i).toQ : ℝ) ≤ ((L0577Hi i).toQ : ℝ) := by
  intro i
  have h : (L0577Cq i).toQ ≤ (L0577Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0577Hwlo : ∀ i, ((L0577Cq i).toQ : ℝ) - ((L0577Lo i).toQ : ℝ) ≤ ((L0577Wq i).toQ : ℝ) := by
  intro i
  have h : (L0577Cq i).toQ - (L0577Lo i).toQ ≤ (L0577Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0577Hwhi : ∀ i, ((L0577Hi i).toQ : ℝ) - ((L0577Cq i).toQ : ℝ) ≤ ((L0577Wq i).toQ : ℝ) := by
  intro i
  have h : (L0577Hi i).toQ - (L0577Cq i).toQ ≤ (L0577Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0577Ctx : NLCtx L0577Cert :=
  mkCtx L0577Cert L0577Hlo L0577Hhi L0577Hwlo L0577Hwhi

/-- **The packed terminal accepts `L0577`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0577Term : pCheckTerm L0577W L0577Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0577TermPos : ∀ x ∈ L0577Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0577Ctx) L0577W_le L0577W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0577Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0577Shape pshapes_len)
    L0577Shape hpos hfoldPS L0577Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0577Bank {x : Fin 6 → ℝ} (hx : x ∈ L0577Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0577TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0578 -/

def L0578Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0578Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0578Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0578Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0578Cert : NLICert6 := mkRad2Cert L0578Lo L0578Hi L0578Cq L0578Wq

def L0578W : Fin 6 → PInt := rad2W L0578Cert

theorem L0578W_le : ∀ i, (L0578Cert.wq i).toQ ≤ (L0578W i).toQ := rad2W_le _

theorem L0578W_nonneg : ∀ i, 0 ≤ (L0578Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0578Wq i).toQ := by fin_cases i <;> norm_num [L0578Wq, QR.toQ]
  exact h

theorem L0578Shape : L0578Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0578Hlo : ∀ i, ((L0578Lo i).toQ : ℝ) ≤ ((L0578Cq i).toQ : ℝ) := by
  intro i
  have h : (L0578Lo i).toQ ≤ (L0578Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0578Hhi : ∀ i, ((L0578Cq i).toQ : ℝ) ≤ ((L0578Hi i).toQ : ℝ) := by
  intro i
  have h : (L0578Cq i).toQ ≤ (L0578Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0578Hwlo : ∀ i, ((L0578Cq i).toQ : ℝ) - ((L0578Lo i).toQ : ℝ) ≤ ((L0578Wq i).toQ : ℝ) := by
  intro i
  have h : (L0578Cq i).toQ - (L0578Lo i).toQ ≤ (L0578Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0578Hwhi : ∀ i, ((L0578Hi i).toQ : ℝ) - ((L0578Cq i).toQ : ℝ) ≤ ((L0578Wq i).toQ : ℝ) := by
  intro i
  have h : (L0578Hi i).toQ - (L0578Cq i).toQ ≤ (L0578Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0578Ctx : NLCtx L0578Cert :=
  mkCtx L0578Cert L0578Hlo L0578Hhi L0578Hwlo L0578Hwhi

/-- **The packed terminal accepts `L0578`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0578Term : pCheckTerm L0578W L0578Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0578TermPos : ∀ x ∈ L0578Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0578Ctx) L0578W_le L0578W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0578Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0578Shape pshapes_len)
    L0578Shape hpos hfoldPS L0578Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0578Bank {x : Fin 6 → ℝ} (hx : x ∈ L0578Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0578TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0579 -/

def L0579Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0579Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(52897 : Int), 24999⟩]
def L0579Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(420279 : Int), 199999⟩]
def L0579Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0579Cert : NLICert6 := mkRad2Cert L0579Lo L0579Hi L0579Cq L0579Wq

def L0579W : Fin 6 → PInt := rad2W L0579Cert

theorem L0579W_le : ∀ i, (L0579Cert.wq i).toQ ≤ (L0579W i).toQ := rad2W_le _

theorem L0579W_nonneg : ∀ i, 0 ≤ (L0579Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0579Wq i).toQ := by fin_cases i <;> norm_num [L0579Wq, QR.toQ]
  exact h

theorem L0579Shape : L0579Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0579Hlo : ∀ i, ((L0579Lo i).toQ : ℝ) ≤ ((L0579Cq i).toQ : ℝ) := by
  intro i
  have h : (L0579Lo i).toQ ≤ (L0579Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0579Hhi : ∀ i, ((L0579Cq i).toQ : ℝ) ≤ ((L0579Hi i).toQ : ℝ) := by
  intro i
  have h : (L0579Cq i).toQ ≤ (L0579Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0579Hwlo : ∀ i, ((L0579Cq i).toQ : ℝ) - ((L0579Lo i).toQ : ℝ) ≤ ((L0579Wq i).toQ : ℝ) := by
  intro i
  have h : (L0579Cq i).toQ - (L0579Lo i).toQ ≤ (L0579Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0579Hwhi : ∀ i, ((L0579Hi i).toQ : ℝ) - ((L0579Cq i).toQ : ℝ) ≤ ((L0579Wq i).toQ : ℝ) := by
  intro i
  have h : (L0579Hi i).toQ - (L0579Cq i).toQ ≤ (L0579Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0579Ctx : NLCtx L0579Cert :=
  mkCtx L0579Cert L0579Hlo L0579Hhi L0579Hwlo L0579Hwhi

/-- **The packed terminal accepts `L0579`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0579Term : pCheckTerm L0579W L0579Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0579TermPos : ∀ x ∈ L0579Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0579Ctx) L0579W_le L0579W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0579Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0579Shape pshapes_len)
    L0579Shape hpos hfoldPS L0579Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0579Bank {x : Fin 6 → ℝ} (hx : x ∈ L0579Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0579TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0580 -/

def L0580Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0580Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0580Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(420279 : Int), 199999⟩]
def L0580Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0580Cert : NLICert6 := mkRad2Cert L0580Lo L0580Hi L0580Cq L0580Wq

def L0580W : Fin 6 → PInt := rad2W L0580Cert

theorem L0580W_le : ∀ i, (L0580Cert.wq i).toQ ≤ (L0580W i).toQ := rad2W_le _

theorem L0580W_nonneg : ∀ i, 0 ≤ (L0580Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0580Wq i).toQ := by fin_cases i <;> norm_num [L0580Wq, QR.toQ]
  exact h

theorem L0580Shape : L0580Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0580Hlo : ∀ i, ((L0580Lo i).toQ : ℝ) ≤ ((L0580Cq i).toQ : ℝ) := by
  intro i
  have h : (L0580Lo i).toQ ≤ (L0580Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0580Hhi : ∀ i, ((L0580Cq i).toQ : ℝ) ≤ ((L0580Hi i).toQ : ℝ) := by
  intro i
  have h : (L0580Cq i).toQ ≤ (L0580Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0580Hwlo : ∀ i, ((L0580Cq i).toQ : ℝ) - ((L0580Lo i).toQ : ℝ) ≤ ((L0580Wq i).toQ : ℝ) := by
  intro i
  have h : (L0580Cq i).toQ - (L0580Lo i).toQ ≤ (L0580Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0580Hwhi : ∀ i, ((L0580Hi i).toQ : ℝ) - ((L0580Cq i).toQ : ℝ) ≤ ((L0580Wq i).toQ : ℝ) := by
  intro i
  have h : (L0580Hi i).toQ - (L0580Cq i).toQ ≤ (L0580Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0580Ctx : NLCtx L0580Cert :=
  mkCtx L0580Cert L0580Hlo L0580Hhi L0580Hwlo L0580Hwhi

/-- **The packed terminal accepts `L0580`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0580Term : pCheckTerm L0580W L0580Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0580TermPos : ∀ x ∈ L0580Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0580Ctx) L0580W_le L0580W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0580Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0580Shape pshapes_len)
    L0580Shape hpos hfoldPS L0580Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0580Bank {x : Fin 6 → ℝ} (hx : x ∈ L0580Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0580TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0581 -/

def L0581Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0581Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0581Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0581Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0581Cert : NLICert6 := mkRad2Cert L0581Lo L0581Hi L0581Cq L0581Wq

def L0581W : Fin 6 → PInt := rad2W L0581Cert

theorem L0581W_le : ∀ i, (L0581Cert.wq i).toQ ≤ (L0581W i).toQ := rad2W_le _

theorem L0581W_nonneg : ∀ i, 0 ≤ (L0581Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0581Wq i).toQ := by fin_cases i <;> norm_num [L0581Wq, QR.toQ]
  exact h

theorem L0581Shape : L0581Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0581Hlo : ∀ i, ((L0581Lo i).toQ : ℝ) ≤ ((L0581Cq i).toQ : ℝ) := by
  intro i
  have h : (L0581Lo i).toQ ≤ (L0581Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0581Hhi : ∀ i, ((L0581Cq i).toQ : ℝ) ≤ ((L0581Hi i).toQ : ℝ) := by
  intro i
  have h : (L0581Cq i).toQ ≤ (L0581Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0581Hwlo : ∀ i, ((L0581Cq i).toQ : ℝ) - ((L0581Lo i).toQ : ℝ) ≤ ((L0581Wq i).toQ : ℝ) := by
  intro i
  have h : (L0581Cq i).toQ - (L0581Lo i).toQ ≤ (L0581Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0581Hwhi : ∀ i, ((L0581Hi i).toQ : ℝ) - ((L0581Cq i).toQ : ℝ) ≤ ((L0581Wq i).toQ : ℝ) := by
  intro i
  have h : (L0581Hi i).toQ - (L0581Cq i).toQ ≤ (L0581Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0581Ctx : NLCtx L0581Cert :=
  mkCtx L0581Cert L0581Hlo L0581Hhi L0581Hwlo L0581Hwhi

/-- **The packed terminal accepts `L0581`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0581Term : pCheckTerm L0581W L0581Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0581TermPos : ∀ x ∈ L0581Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0581Ctx) L0581W_le L0581W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0581Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0581Shape pshapes_len)
    L0581Shape hpos hfoldPS L0581Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0581Bank {x : Fin 6 → ℝ} (hx : x ∈ L0581Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0581TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0582 -/

def L0582Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0582Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0582Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0582Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0582Cert : NLICert6 := mkRad2Cert L0582Lo L0582Hi L0582Cq L0582Wq

def L0582W : Fin 6 → PInt := rad2W L0582Cert

theorem L0582W_le : ∀ i, (L0582Cert.wq i).toQ ≤ (L0582W i).toQ := rad2W_le _

theorem L0582W_nonneg : ∀ i, 0 ≤ (L0582Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0582Wq i).toQ := by fin_cases i <;> norm_num [L0582Wq, QR.toQ]
  exact h

theorem L0582Shape : L0582Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0582Hlo : ∀ i, ((L0582Lo i).toQ : ℝ) ≤ ((L0582Cq i).toQ : ℝ) := by
  intro i
  have h : (L0582Lo i).toQ ≤ (L0582Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0582Hhi : ∀ i, ((L0582Cq i).toQ : ℝ) ≤ ((L0582Hi i).toQ : ℝ) := by
  intro i
  have h : (L0582Cq i).toQ ≤ (L0582Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0582Hwlo : ∀ i, ((L0582Cq i).toQ : ℝ) - ((L0582Lo i).toQ : ℝ) ≤ ((L0582Wq i).toQ : ℝ) := by
  intro i
  have h : (L0582Cq i).toQ - (L0582Lo i).toQ ≤ (L0582Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0582Hwhi : ∀ i, ((L0582Hi i).toQ : ℝ) - ((L0582Cq i).toQ : ℝ) ≤ ((L0582Wq i).toQ : ℝ) := by
  intro i
  have h : (L0582Hi i).toQ - (L0582Cq i).toQ ≤ (L0582Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0582Ctx : NLCtx L0582Cert :=
  mkCtx L0582Cert L0582Hlo L0582Hhi L0582Hwlo L0582Hwhi

/-- **The packed terminal accepts `L0582`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0582Term : pCheckTerm L0582W L0582Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0582TermPos : ∀ x ∈ L0582Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0582Ctx) L0582W_le L0582W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0582Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0582Shape pshapes_len)
    L0582Shape hpos hfoldPS L0582Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0582Bank {x : Fin 6 → ℝ} (hx : x ∈ L0582Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0582TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0583 -/

def L0583Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0583Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0583Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0583Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0583Cert : NLICert6 := mkRad2Cert L0583Lo L0583Hi L0583Cq L0583Wq

def L0583W : Fin 6 → PInt := rad2W L0583Cert

theorem L0583W_le : ∀ i, (L0583Cert.wq i).toQ ≤ (L0583W i).toQ := rad2W_le _

theorem L0583W_nonneg : ∀ i, 0 ≤ (L0583Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0583Wq i).toQ := by fin_cases i <;> norm_num [L0583Wq, QR.toQ]
  exact h

theorem L0583Shape : L0583Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0583Hlo : ∀ i, ((L0583Lo i).toQ : ℝ) ≤ ((L0583Cq i).toQ : ℝ) := by
  intro i
  have h : (L0583Lo i).toQ ≤ (L0583Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0583Hhi : ∀ i, ((L0583Cq i).toQ : ℝ) ≤ ((L0583Hi i).toQ : ℝ) := by
  intro i
  have h : (L0583Cq i).toQ ≤ (L0583Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0583Hwlo : ∀ i, ((L0583Cq i).toQ : ℝ) - ((L0583Lo i).toQ : ℝ) ≤ ((L0583Wq i).toQ : ℝ) := by
  intro i
  have h : (L0583Cq i).toQ - (L0583Lo i).toQ ≤ (L0583Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0583Hwhi : ∀ i, ((L0583Hi i).toQ : ℝ) - ((L0583Cq i).toQ : ℝ) ≤ ((L0583Wq i).toQ : ℝ) := by
  intro i
  have h : (L0583Hi i).toQ - (L0583Cq i).toQ ≤ (L0583Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0583Ctx : NLCtx L0583Cert :=
  mkCtx L0583Cert L0583Hlo L0583Hhi L0583Hwlo L0583Hwhi

/-- **The packed terminal accepts `L0583`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0583Term : pCheckTerm L0583W L0583Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0583TermPos : ∀ x ∈ L0583Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0583Ctx) L0583W_le L0583W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0583Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0583Shape pshapes_len)
    L0583Shape hpos hfoldPS L0583Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0583Bank {x : Fin 6 → ℝ} (hx : x ∈ L0583Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0583TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0584 -/

def L0584Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0584Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0584Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0584Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0584Cert : NLICert6 := mkRad2Cert L0584Lo L0584Hi L0584Cq L0584Wq

def L0584W : Fin 6 → PInt := rad2W L0584Cert

theorem L0584W_le : ∀ i, (L0584Cert.wq i).toQ ≤ (L0584W i).toQ := rad2W_le _

theorem L0584W_nonneg : ∀ i, 0 ≤ (L0584Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0584Wq i).toQ := by fin_cases i <;> norm_num [L0584Wq, QR.toQ]
  exact h

theorem L0584Shape : L0584Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0584Hlo : ∀ i, ((L0584Lo i).toQ : ℝ) ≤ ((L0584Cq i).toQ : ℝ) := by
  intro i
  have h : (L0584Lo i).toQ ≤ (L0584Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0584Hhi : ∀ i, ((L0584Cq i).toQ : ℝ) ≤ ((L0584Hi i).toQ : ℝ) := by
  intro i
  have h : (L0584Cq i).toQ ≤ (L0584Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0584Hwlo : ∀ i, ((L0584Cq i).toQ : ℝ) - ((L0584Lo i).toQ : ℝ) ≤ ((L0584Wq i).toQ : ℝ) := by
  intro i
  have h : (L0584Cq i).toQ - (L0584Lo i).toQ ≤ (L0584Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0584Hwhi : ∀ i, ((L0584Hi i).toQ : ℝ) - ((L0584Cq i).toQ : ℝ) ≤ ((L0584Wq i).toQ : ℝ) := by
  intro i
  have h : (L0584Hi i).toQ - (L0584Cq i).toQ ≤ (L0584Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0584Ctx : NLCtx L0584Cert :=
  mkCtx L0584Cert L0584Hlo L0584Hhi L0584Hwlo L0584Hwhi

/-- **The packed terminal accepts `L0584`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0584Term : pCheckTerm L0584W L0584Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0584TermPos : ∀ x ∈ L0584Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0584Ctx) L0584W_le L0584W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0584Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0584Shape pshapes_len)
    L0584Shape hpos hfoldPS L0584Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0584Bank {x : Fin 6 → ℝ} (hx : x ∈ L0584Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0584TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0585 -/

def L0585Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0585Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0585Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0585Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0585Cert : NLICert6 := mkRad2Cert L0585Lo L0585Hi L0585Cq L0585Wq

def L0585W : Fin 6 → PInt := rad2W L0585Cert

theorem L0585W_le : ∀ i, (L0585Cert.wq i).toQ ≤ (L0585W i).toQ := rad2W_le _

theorem L0585W_nonneg : ∀ i, 0 ≤ (L0585Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0585Wq i).toQ := by fin_cases i <;> norm_num [L0585Wq, QR.toQ]
  exact h

theorem L0585Shape : L0585Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0585Hlo : ∀ i, ((L0585Lo i).toQ : ℝ) ≤ ((L0585Cq i).toQ : ℝ) := by
  intro i
  have h : (L0585Lo i).toQ ≤ (L0585Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0585Hhi : ∀ i, ((L0585Cq i).toQ : ℝ) ≤ ((L0585Hi i).toQ : ℝ) := by
  intro i
  have h : (L0585Cq i).toQ ≤ (L0585Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0585Hwlo : ∀ i, ((L0585Cq i).toQ : ℝ) - ((L0585Lo i).toQ : ℝ) ≤ ((L0585Wq i).toQ : ℝ) := by
  intro i
  have h : (L0585Cq i).toQ - (L0585Lo i).toQ ≤ (L0585Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0585Hwhi : ∀ i, ((L0585Hi i).toQ : ℝ) - ((L0585Cq i).toQ : ℝ) ≤ ((L0585Wq i).toQ : ℝ) := by
  intro i
  have h : (L0585Hi i).toQ - (L0585Cq i).toQ ≤ (L0585Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0585Ctx : NLCtx L0585Cert :=
  mkCtx L0585Cert L0585Hlo L0585Hhi L0585Hwlo L0585Hwhi

/-- **The packed terminal accepts `L0585`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0585Term : pCheckTerm L0585W L0585Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0585TermPos : ∀ x ∈ L0585Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0585Ctx) L0585W_le L0585W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0585Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0585Shape pshapes_len)
    L0585Shape hpos hfoldPS L0585Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0585Bank {x : Fin 6 → ℝ} (hx : x ∈ L0585Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0585TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0586 -/

def L0586Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0586Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0586Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0586Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0586Cert : NLICert6 := mkRad2Cert L0586Lo L0586Hi L0586Cq L0586Wq

def L0586W : Fin 6 → PInt := rad2W L0586Cert

theorem L0586W_le : ∀ i, (L0586Cert.wq i).toQ ≤ (L0586W i).toQ := rad2W_le _

theorem L0586W_nonneg : ∀ i, 0 ≤ (L0586Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0586Wq i).toQ := by fin_cases i <;> norm_num [L0586Wq, QR.toQ]
  exact h

theorem L0586Shape : L0586Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0586Hlo : ∀ i, ((L0586Lo i).toQ : ℝ) ≤ ((L0586Cq i).toQ : ℝ) := by
  intro i
  have h : (L0586Lo i).toQ ≤ (L0586Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0586Hhi : ∀ i, ((L0586Cq i).toQ : ℝ) ≤ ((L0586Hi i).toQ : ℝ) := by
  intro i
  have h : (L0586Cq i).toQ ≤ (L0586Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0586Hwlo : ∀ i, ((L0586Cq i).toQ : ℝ) - ((L0586Lo i).toQ : ℝ) ≤ ((L0586Wq i).toQ : ℝ) := by
  intro i
  have h : (L0586Cq i).toQ - (L0586Lo i).toQ ≤ (L0586Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0586Hwhi : ∀ i, ((L0586Hi i).toQ : ℝ) - ((L0586Cq i).toQ : ℝ) ≤ ((L0586Wq i).toQ : ℝ) := by
  intro i
  have h : (L0586Hi i).toQ - (L0586Cq i).toQ ≤ (L0586Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0586Ctx : NLCtx L0586Cert :=
  mkCtx L0586Cert L0586Hlo L0586Hhi L0586Hwlo L0586Hwhi

/-- **The packed terminal accepts `L0586`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0586Term : pCheckTerm L0586W L0586Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0586TermPos : ∀ x ∈ L0586Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0586Ctx) L0586W_le L0586W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0586Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0586Shape pshapes_len)
    L0586Shape hpos hfoldPS L0586Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0586Bank {x : Fin 6 → ℝ} (hx : x ∈ L0586Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0586TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0587 -/

def L0587Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0587Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0587Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0587Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0587Cert : NLICert6 := mkRad2Cert L0587Lo L0587Hi L0587Cq L0587Wq

def L0587W : Fin 6 → PInt := rad2W L0587Cert

theorem L0587W_le : ∀ i, (L0587Cert.wq i).toQ ≤ (L0587W i).toQ := rad2W_le _

theorem L0587W_nonneg : ∀ i, 0 ≤ (L0587Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0587Wq i).toQ := by fin_cases i <;> norm_num [L0587Wq, QR.toQ]
  exact h

theorem L0587Shape : L0587Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0587Hlo : ∀ i, ((L0587Lo i).toQ : ℝ) ≤ ((L0587Cq i).toQ : ℝ) := by
  intro i
  have h : (L0587Lo i).toQ ≤ (L0587Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0587Hhi : ∀ i, ((L0587Cq i).toQ : ℝ) ≤ ((L0587Hi i).toQ : ℝ) := by
  intro i
  have h : (L0587Cq i).toQ ≤ (L0587Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0587Hwlo : ∀ i, ((L0587Cq i).toQ : ℝ) - ((L0587Lo i).toQ : ℝ) ≤ ((L0587Wq i).toQ : ℝ) := by
  intro i
  have h : (L0587Cq i).toQ - (L0587Lo i).toQ ≤ (L0587Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0587Hwhi : ∀ i, ((L0587Hi i).toQ : ℝ) - ((L0587Cq i).toQ : ℝ) ≤ ((L0587Wq i).toQ : ℝ) := by
  intro i
  have h : (L0587Hi i).toQ - (L0587Cq i).toQ ≤ (L0587Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0587Ctx : NLCtx L0587Cert :=
  mkCtx L0587Cert L0587Hlo L0587Hhi L0587Hwlo L0587Hwhi

/-- **The packed terminal accepts `L0587`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0587Term : pCheckTerm L0587W L0587Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0587TermPos : ∀ x ∈ L0587Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0587Ctx) L0587W_le L0587W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0587Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0587Shape pshapes_len)
    L0587Shape hpos hfoldPS L0587Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0587Bank {x : Fin 6 → ℝ} (hx : x ∈ L0587Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0587TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0588 -/

def L0588Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0588Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0588Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0588Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0588Cert : NLICert6 := mkRad2Cert L0588Lo L0588Hi L0588Cq L0588Wq

def L0588W : Fin 6 → PInt := rad2W L0588Cert

theorem L0588W_le : ∀ i, (L0588Cert.wq i).toQ ≤ (L0588W i).toQ := rad2W_le _

theorem L0588W_nonneg : ∀ i, 0 ≤ (L0588Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0588Wq i).toQ := by fin_cases i <;> norm_num [L0588Wq, QR.toQ]
  exact h

theorem L0588Shape : L0588Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0588Hlo : ∀ i, ((L0588Lo i).toQ : ℝ) ≤ ((L0588Cq i).toQ : ℝ) := by
  intro i
  have h : (L0588Lo i).toQ ≤ (L0588Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0588Hhi : ∀ i, ((L0588Cq i).toQ : ℝ) ≤ ((L0588Hi i).toQ : ℝ) := by
  intro i
  have h : (L0588Cq i).toQ ≤ (L0588Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0588Hwlo : ∀ i, ((L0588Cq i).toQ : ℝ) - ((L0588Lo i).toQ : ℝ) ≤ ((L0588Wq i).toQ : ℝ) := by
  intro i
  have h : (L0588Cq i).toQ - (L0588Lo i).toQ ≤ (L0588Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0588Hwhi : ∀ i, ((L0588Hi i).toQ : ℝ) - ((L0588Cq i).toQ : ℝ) ≤ ((L0588Wq i).toQ : ℝ) := by
  intro i
  have h : (L0588Hi i).toQ - (L0588Cq i).toQ ≤ (L0588Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0588Ctx : NLCtx L0588Cert :=
  mkCtx L0588Cert L0588Hlo L0588Hhi L0588Hwlo L0588Hwhi

/-- **The packed terminal accepts `L0588`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0588Term : pCheckTerm L0588W L0588Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0588TermPos : ∀ x ∈ L0588Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0588Ctx) L0588W_le L0588W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0588Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0588Shape pshapes_len)
    L0588Shape hpos hfoldPS L0588Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0588Bank {x : Fin 6 → ℝ} (hx : x ∈ L0588Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0588TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0589 -/

def L0589Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0589Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0589Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0589Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0589Cert : NLICert6 := mkRad2Cert L0589Lo L0589Hi L0589Cq L0589Wq

def L0589W : Fin 6 → PInt := rad2W L0589Cert

theorem L0589W_le : ∀ i, (L0589Cert.wq i).toQ ≤ (L0589W i).toQ := rad2W_le _

theorem L0589W_nonneg : ∀ i, 0 ≤ (L0589Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0589Wq i).toQ := by fin_cases i <;> norm_num [L0589Wq, QR.toQ]
  exact h

theorem L0589Shape : L0589Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0589Hlo : ∀ i, ((L0589Lo i).toQ : ℝ) ≤ ((L0589Cq i).toQ : ℝ) := by
  intro i
  have h : (L0589Lo i).toQ ≤ (L0589Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0589Hhi : ∀ i, ((L0589Cq i).toQ : ℝ) ≤ ((L0589Hi i).toQ : ℝ) := by
  intro i
  have h : (L0589Cq i).toQ ≤ (L0589Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0589Hwlo : ∀ i, ((L0589Cq i).toQ : ℝ) - ((L0589Lo i).toQ : ℝ) ≤ ((L0589Wq i).toQ : ℝ) := by
  intro i
  have h : (L0589Cq i).toQ - (L0589Lo i).toQ ≤ (L0589Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0589Hwhi : ∀ i, ((L0589Hi i).toQ : ℝ) - ((L0589Cq i).toQ : ℝ) ≤ ((L0589Wq i).toQ : ℝ) := by
  intro i
  have h : (L0589Hi i).toQ - (L0589Cq i).toQ ≤ (L0589Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0589Ctx : NLCtx L0589Cert :=
  mkCtx L0589Cert L0589Hlo L0589Hhi L0589Hwlo L0589Hwhi

/-- **The packed terminal accepts `L0589`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0589Term : pCheckTerm L0589W L0589Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0589TermPos : ∀ x ∈ L0589Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0589Ctx) L0589W_le L0589W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0589Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0589Shape pshapes_len)
    L0589Shape hpos hfoldPS L0589Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0589Bank {x : Fin 6 → ℝ} (hx : x ∈ L0589Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0589TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0590 -/

def L0590Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0590Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0590Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0590Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0590Cert : NLICert6 := mkRad2Cert L0590Lo L0590Hi L0590Cq L0590Wq

def L0590W : Fin 6 → PInt := rad2W L0590Cert

theorem L0590W_le : ∀ i, (L0590Cert.wq i).toQ ≤ (L0590W i).toQ := rad2W_le _

theorem L0590W_nonneg : ∀ i, 0 ≤ (L0590Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0590Wq i).toQ := by fin_cases i <;> norm_num [L0590Wq, QR.toQ]
  exact h

theorem L0590Shape : L0590Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0590Hlo : ∀ i, ((L0590Lo i).toQ : ℝ) ≤ ((L0590Cq i).toQ : ℝ) := by
  intro i
  have h : (L0590Lo i).toQ ≤ (L0590Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0590Hhi : ∀ i, ((L0590Cq i).toQ : ℝ) ≤ ((L0590Hi i).toQ : ℝ) := by
  intro i
  have h : (L0590Cq i).toQ ≤ (L0590Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0590Hwlo : ∀ i, ((L0590Cq i).toQ : ℝ) - ((L0590Lo i).toQ : ℝ) ≤ ((L0590Wq i).toQ : ℝ) := by
  intro i
  have h : (L0590Cq i).toQ - (L0590Lo i).toQ ≤ (L0590Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0590Hwhi : ∀ i, ((L0590Hi i).toQ : ℝ) - ((L0590Cq i).toQ : ℝ) ≤ ((L0590Wq i).toQ : ℝ) := by
  intro i
  have h : (L0590Hi i).toQ - (L0590Cq i).toQ ≤ (L0590Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0590Ctx : NLCtx L0590Cert :=
  mkCtx L0590Cert L0590Hlo L0590Hhi L0590Hwlo L0590Hwhi

/-- **The packed terminal accepts `L0590`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0590Term : pCheckTerm L0590W L0590Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0590TermPos : ∀ x ∈ L0590Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0590Ctx) L0590W_le L0590W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0590Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0590Shape pshapes_len)
    L0590Shape hpos hfoldPS L0590Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0590Bank {x : Fin 6 → ℝ} (hx : x ∈ L0590Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0590TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0591 -/

def L0591Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0591Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0591Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0591Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0591Cert : NLICert6 := mkRad2Cert L0591Lo L0591Hi L0591Cq L0591Wq

def L0591W : Fin 6 → PInt := rad2W L0591Cert

theorem L0591W_le : ∀ i, (L0591Cert.wq i).toQ ≤ (L0591W i).toQ := rad2W_le _

theorem L0591W_nonneg : ∀ i, 0 ≤ (L0591Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0591Wq i).toQ := by fin_cases i <;> norm_num [L0591Wq, QR.toQ]
  exact h

theorem L0591Shape : L0591Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0591Hlo : ∀ i, ((L0591Lo i).toQ : ℝ) ≤ ((L0591Cq i).toQ : ℝ) := by
  intro i
  have h : (L0591Lo i).toQ ≤ (L0591Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0591Hhi : ∀ i, ((L0591Cq i).toQ : ℝ) ≤ ((L0591Hi i).toQ : ℝ) := by
  intro i
  have h : (L0591Cq i).toQ ≤ (L0591Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0591Hwlo : ∀ i, ((L0591Cq i).toQ : ℝ) - ((L0591Lo i).toQ : ℝ) ≤ ((L0591Wq i).toQ : ℝ) := by
  intro i
  have h : (L0591Cq i).toQ - (L0591Lo i).toQ ≤ (L0591Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0591Hwhi : ∀ i, ((L0591Hi i).toQ : ℝ) - ((L0591Cq i).toQ : ℝ) ≤ ((L0591Wq i).toQ : ℝ) := by
  intro i
  have h : (L0591Hi i).toQ - (L0591Cq i).toQ ≤ (L0591Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0591Ctx : NLCtx L0591Cert :=
  mkCtx L0591Cert L0591Hlo L0591Hhi L0591Hwlo L0591Hwhi

/-- **The packed terminal accepts `L0591`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0591Term : pCheckTerm L0591W L0591Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0591TermPos : ∀ x ∈ L0591Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0591Ctx) L0591W_le L0591W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0591Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0591Shape pshapes_len)
    L0591Shape hpos hfoldPS L0591Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0591Bank {x : Fin 6 → ℝ} (hx : x ∈ L0591Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0591TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
