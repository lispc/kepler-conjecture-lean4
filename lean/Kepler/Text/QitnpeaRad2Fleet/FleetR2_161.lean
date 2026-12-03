/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_161 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2576 -/

def L2576Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2576Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2576Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2576Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2576Cert : NLICert6 := mkRad2Cert L2576Lo L2576Hi L2576Cq L2576Wq

def L2576W : Fin 6 → PInt := rad2W L2576Cert

theorem L2576W_le : ∀ i, (L2576Cert.wq i).toQ ≤ (L2576W i).toQ := rad2W_le _

theorem L2576W_nonneg : ∀ i, 0 ≤ (L2576Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2576Wq i).toQ := by fin_cases i <;> norm_num [L2576Wq, QR.toQ]
  exact h

theorem L2576Shape : L2576Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2576Hlo : ∀ i, ((L2576Lo i).toQ : ℝ) ≤ ((L2576Cq i).toQ : ℝ) := by
  intro i
  have h : (L2576Lo i).toQ ≤ (L2576Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2576Hhi : ∀ i, ((L2576Cq i).toQ : ℝ) ≤ ((L2576Hi i).toQ : ℝ) := by
  intro i
  have h : (L2576Cq i).toQ ≤ (L2576Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2576Hwlo : ∀ i, ((L2576Cq i).toQ : ℝ) - ((L2576Lo i).toQ : ℝ) ≤ ((L2576Wq i).toQ : ℝ) := by
  intro i
  have h : (L2576Cq i).toQ - (L2576Lo i).toQ ≤ (L2576Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2576Hwhi : ∀ i, ((L2576Hi i).toQ : ℝ) - ((L2576Cq i).toQ : ℝ) ≤ ((L2576Wq i).toQ : ℝ) := by
  intro i
  have h : (L2576Hi i).toQ - (L2576Cq i).toQ ≤ (L2576Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2576Ctx : NLCtx L2576Cert :=
  mkCtx L2576Cert L2576Hlo L2576Hhi L2576Hwlo L2576Hwhi

/-- **The packed terminal accepts `L2576`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2576Term : pCheckTerm L2576W L2576Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2576TermPos : ∀ x ∈ L2576Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2576Ctx) L2576W_le L2576W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2576Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2576Shape pshapes_len)
    L2576Shape hpos hfoldPS L2576Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2576Bank {x : Fin 6 → ℝ} (hx : x ∈ L2576Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2576TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2577 -/

def L2577Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2577Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2577Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2577Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2577Cert : NLICert6 := mkRad2Cert L2577Lo L2577Hi L2577Cq L2577Wq

def L2577W : Fin 6 → PInt := rad2W L2577Cert

theorem L2577W_le : ∀ i, (L2577Cert.wq i).toQ ≤ (L2577W i).toQ := rad2W_le _

theorem L2577W_nonneg : ∀ i, 0 ≤ (L2577Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2577Wq i).toQ := by fin_cases i <;> norm_num [L2577Wq, QR.toQ]
  exact h

theorem L2577Shape : L2577Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2577Hlo : ∀ i, ((L2577Lo i).toQ : ℝ) ≤ ((L2577Cq i).toQ : ℝ) := by
  intro i
  have h : (L2577Lo i).toQ ≤ (L2577Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2577Hhi : ∀ i, ((L2577Cq i).toQ : ℝ) ≤ ((L2577Hi i).toQ : ℝ) := by
  intro i
  have h : (L2577Cq i).toQ ≤ (L2577Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2577Hwlo : ∀ i, ((L2577Cq i).toQ : ℝ) - ((L2577Lo i).toQ : ℝ) ≤ ((L2577Wq i).toQ : ℝ) := by
  intro i
  have h : (L2577Cq i).toQ - (L2577Lo i).toQ ≤ (L2577Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2577Hwhi : ∀ i, ((L2577Hi i).toQ : ℝ) - ((L2577Cq i).toQ : ℝ) ≤ ((L2577Wq i).toQ : ℝ) := by
  intro i
  have h : (L2577Hi i).toQ - (L2577Cq i).toQ ≤ (L2577Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2577Ctx : NLCtx L2577Cert :=
  mkCtx L2577Cert L2577Hlo L2577Hhi L2577Hwlo L2577Hwhi

/-- **The packed terminal accepts `L2577`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2577Term : pCheckTerm L2577W L2577Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2577TermPos : ∀ x ∈ L2577Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2577Ctx) L2577W_le L2577W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2577Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2577Shape pshapes_len)
    L2577Shape hpos hfoldPS L2577Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2577Bank {x : Fin 6 → ℝ} (hx : x ∈ L2577Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2577TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2578 -/

def L2578Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2578Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2578Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2578Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2578Cert : NLICert6 := mkRad2Cert L2578Lo L2578Hi L2578Cq L2578Wq

def L2578W : Fin 6 → PInt := rad2W L2578Cert

theorem L2578W_le : ∀ i, (L2578Cert.wq i).toQ ≤ (L2578W i).toQ := rad2W_le _

theorem L2578W_nonneg : ∀ i, 0 ≤ (L2578Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2578Wq i).toQ := by fin_cases i <;> norm_num [L2578Wq, QR.toQ]
  exact h

theorem L2578Shape : L2578Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2578Hlo : ∀ i, ((L2578Lo i).toQ : ℝ) ≤ ((L2578Cq i).toQ : ℝ) := by
  intro i
  have h : (L2578Lo i).toQ ≤ (L2578Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2578Hhi : ∀ i, ((L2578Cq i).toQ : ℝ) ≤ ((L2578Hi i).toQ : ℝ) := by
  intro i
  have h : (L2578Cq i).toQ ≤ (L2578Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2578Hwlo : ∀ i, ((L2578Cq i).toQ : ℝ) - ((L2578Lo i).toQ : ℝ) ≤ ((L2578Wq i).toQ : ℝ) := by
  intro i
  have h : (L2578Cq i).toQ - (L2578Lo i).toQ ≤ (L2578Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2578Hwhi : ∀ i, ((L2578Hi i).toQ : ℝ) - ((L2578Cq i).toQ : ℝ) ≤ ((L2578Wq i).toQ : ℝ) := by
  intro i
  have h : (L2578Hi i).toQ - (L2578Cq i).toQ ≤ (L2578Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2578Ctx : NLCtx L2578Cert :=
  mkCtx L2578Cert L2578Hlo L2578Hhi L2578Hwlo L2578Hwhi

/-- **The packed terminal accepts `L2578`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2578Term : pCheckTerm L2578W L2578Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2578TermPos : ∀ x ∈ L2578Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2578Ctx) L2578W_le L2578W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2578Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2578Shape pshapes_len)
    L2578Shape hpos hfoldPS L2578Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2578Bank {x : Fin 6 → ℝ} (hx : x ∈ L2578Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2578TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2579 -/

def L2579Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2579Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2579Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2579Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2579Cert : NLICert6 := mkRad2Cert L2579Lo L2579Hi L2579Cq L2579Wq

def L2579W : Fin 6 → PInt := rad2W L2579Cert

theorem L2579W_le : ∀ i, (L2579Cert.wq i).toQ ≤ (L2579W i).toQ := rad2W_le _

theorem L2579W_nonneg : ∀ i, 0 ≤ (L2579Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2579Wq i).toQ := by fin_cases i <;> norm_num [L2579Wq, QR.toQ]
  exact h

theorem L2579Shape : L2579Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2579Hlo : ∀ i, ((L2579Lo i).toQ : ℝ) ≤ ((L2579Cq i).toQ : ℝ) := by
  intro i
  have h : (L2579Lo i).toQ ≤ (L2579Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2579Hhi : ∀ i, ((L2579Cq i).toQ : ℝ) ≤ ((L2579Hi i).toQ : ℝ) := by
  intro i
  have h : (L2579Cq i).toQ ≤ (L2579Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2579Hwlo : ∀ i, ((L2579Cq i).toQ : ℝ) - ((L2579Lo i).toQ : ℝ) ≤ ((L2579Wq i).toQ : ℝ) := by
  intro i
  have h : (L2579Cq i).toQ - (L2579Lo i).toQ ≤ (L2579Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2579Hwhi : ∀ i, ((L2579Hi i).toQ : ℝ) - ((L2579Cq i).toQ : ℝ) ≤ ((L2579Wq i).toQ : ℝ) := by
  intro i
  have h : (L2579Hi i).toQ - (L2579Cq i).toQ ≤ (L2579Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2579Ctx : NLCtx L2579Cert :=
  mkCtx L2579Cert L2579Hlo L2579Hhi L2579Hwlo L2579Hwhi

/-- **The packed terminal accepts `L2579`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2579Term : pCheckTerm L2579W L2579Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2579TermPos : ∀ x ∈ L2579Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2579Ctx) L2579W_le L2579W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2579Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2579Shape pshapes_len)
    L2579Shape hpos hfoldPS L2579Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2579Bank {x : Fin 6 → ℝ} (hx : x ∈ L2579Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2579TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2580 -/

def L2580Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2580Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2580Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2580Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2580Cert : NLICert6 := mkRad2Cert L2580Lo L2580Hi L2580Cq L2580Wq

def L2580W : Fin 6 → PInt := rad2W L2580Cert

theorem L2580W_le : ∀ i, (L2580Cert.wq i).toQ ≤ (L2580W i).toQ := rad2W_le _

theorem L2580W_nonneg : ∀ i, 0 ≤ (L2580Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2580Wq i).toQ := by fin_cases i <;> norm_num [L2580Wq, QR.toQ]
  exact h

theorem L2580Shape : L2580Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2580Hlo : ∀ i, ((L2580Lo i).toQ : ℝ) ≤ ((L2580Cq i).toQ : ℝ) := by
  intro i
  have h : (L2580Lo i).toQ ≤ (L2580Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2580Hhi : ∀ i, ((L2580Cq i).toQ : ℝ) ≤ ((L2580Hi i).toQ : ℝ) := by
  intro i
  have h : (L2580Cq i).toQ ≤ (L2580Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2580Hwlo : ∀ i, ((L2580Cq i).toQ : ℝ) - ((L2580Lo i).toQ : ℝ) ≤ ((L2580Wq i).toQ : ℝ) := by
  intro i
  have h : (L2580Cq i).toQ - (L2580Lo i).toQ ≤ (L2580Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2580Hwhi : ∀ i, ((L2580Hi i).toQ : ℝ) - ((L2580Cq i).toQ : ℝ) ≤ ((L2580Wq i).toQ : ℝ) := by
  intro i
  have h : (L2580Hi i).toQ - (L2580Cq i).toQ ≤ (L2580Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2580Ctx : NLCtx L2580Cert :=
  mkCtx L2580Cert L2580Hlo L2580Hhi L2580Hwlo L2580Hwhi

/-- **The packed terminal accepts `L2580`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2580Term : pCheckTerm L2580W L2580Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2580TermPos : ∀ x ∈ L2580Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2580Ctx) L2580W_le L2580W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2580Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2580Shape pshapes_len)
    L2580Shape hpos hfoldPS L2580Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2580Bank {x : Fin 6 → ℝ} (hx : x ∈ L2580Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2580TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2581 -/

def L2581Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2581Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2581Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2581Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2581Cert : NLICert6 := mkRad2Cert L2581Lo L2581Hi L2581Cq L2581Wq

def L2581W : Fin 6 → PInt := rad2W L2581Cert

theorem L2581W_le : ∀ i, (L2581Cert.wq i).toQ ≤ (L2581W i).toQ := rad2W_le _

theorem L2581W_nonneg : ∀ i, 0 ≤ (L2581Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2581Wq i).toQ := by fin_cases i <;> norm_num [L2581Wq, QR.toQ]
  exact h

theorem L2581Shape : L2581Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2581Hlo : ∀ i, ((L2581Lo i).toQ : ℝ) ≤ ((L2581Cq i).toQ : ℝ) := by
  intro i
  have h : (L2581Lo i).toQ ≤ (L2581Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2581Hhi : ∀ i, ((L2581Cq i).toQ : ℝ) ≤ ((L2581Hi i).toQ : ℝ) := by
  intro i
  have h : (L2581Cq i).toQ ≤ (L2581Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2581Hwlo : ∀ i, ((L2581Cq i).toQ : ℝ) - ((L2581Lo i).toQ : ℝ) ≤ ((L2581Wq i).toQ : ℝ) := by
  intro i
  have h : (L2581Cq i).toQ - (L2581Lo i).toQ ≤ (L2581Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2581Hwhi : ∀ i, ((L2581Hi i).toQ : ℝ) - ((L2581Cq i).toQ : ℝ) ≤ ((L2581Wq i).toQ : ℝ) := by
  intro i
  have h : (L2581Hi i).toQ - (L2581Cq i).toQ ≤ (L2581Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2581Ctx : NLCtx L2581Cert :=
  mkCtx L2581Cert L2581Hlo L2581Hhi L2581Hwlo L2581Hwhi

/-- **The packed terminal accepts `L2581`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2581Term : pCheckTerm L2581W L2581Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2581TermPos : ∀ x ∈ L2581Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2581Ctx) L2581W_le L2581W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2581Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2581Shape pshapes_len)
    L2581Shape hpos hfoldPS L2581Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2581Bank {x : Fin 6 → ℝ} (hx : x ∈ L2581Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2581TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2582 -/

def L2582Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2582Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2582Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2582Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2582Cert : NLICert6 := mkRad2Cert L2582Lo L2582Hi L2582Cq L2582Wq

def L2582W : Fin 6 → PInt := rad2W L2582Cert

theorem L2582W_le : ∀ i, (L2582Cert.wq i).toQ ≤ (L2582W i).toQ := rad2W_le _

theorem L2582W_nonneg : ∀ i, 0 ≤ (L2582Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2582Wq i).toQ := by fin_cases i <;> norm_num [L2582Wq, QR.toQ]
  exact h

theorem L2582Shape : L2582Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2582Hlo : ∀ i, ((L2582Lo i).toQ : ℝ) ≤ ((L2582Cq i).toQ : ℝ) := by
  intro i
  have h : (L2582Lo i).toQ ≤ (L2582Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2582Hhi : ∀ i, ((L2582Cq i).toQ : ℝ) ≤ ((L2582Hi i).toQ : ℝ) := by
  intro i
  have h : (L2582Cq i).toQ ≤ (L2582Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2582Hwlo : ∀ i, ((L2582Cq i).toQ : ℝ) - ((L2582Lo i).toQ : ℝ) ≤ ((L2582Wq i).toQ : ℝ) := by
  intro i
  have h : (L2582Cq i).toQ - (L2582Lo i).toQ ≤ (L2582Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2582Hwhi : ∀ i, ((L2582Hi i).toQ : ℝ) - ((L2582Cq i).toQ : ℝ) ≤ ((L2582Wq i).toQ : ℝ) := by
  intro i
  have h : (L2582Hi i).toQ - (L2582Cq i).toQ ≤ (L2582Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2582Ctx : NLCtx L2582Cert :=
  mkCtx L2582Cert L2582Hlo L2582Hhi L2582Hwlo L2582Hwhi

/-- **The packed terminal accepts `L2582`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2582Term : pCheckTerm L2582W L2582Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2582TermPos : ∀ x ∈ L2582Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2582Ctx) L2582W_le L2582W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2582Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2582Shape pshapes_len)
    L2582Shape hpos hfoldPS L2582Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2582Bank {x : Fin 6 → ℝ} (hx : x ∈ L2582Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2582TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2583 -/

def L2583Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2583Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2583Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2583Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2583Cert : NLICert6 := mkRad2Cert L2583Lo L2583Hi L2583Cq L2583Wq

def L2583W : Fin 6 → PInt := rad2W L2583Cert

theorem L2583W_le : ∀ i, (L2583Cert.wq i).toQ ≤ (L2583W i).toQ := rad2W_le _

theorem L2583W_nonneg : ∀ i, 0 ≤ (L2583Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2583Wq i).toQ := by fin_cases i <;> norm_num [L2583Wq, QR.toQ]
  exact h

theorem L2583Shape : L2583Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2583Hlo : ∀ i, ((L2583Lo i).toQ : ℝ) ≤ ((L2583Cq i).toQ : ℝ) := by
  intro i
  have h : (L2583Lo i).toQ ≤ (L2583Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2583Hhi : ∀ i, ((L2583Cq i).toQ : ℝ) ≤ ((L2583Hi i).toQ : ℝ) := by
  intro i
  have h : (L2583Cq i).toQ ≤ (L2583Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2583Hwlo : ∀ i, ((L2583Cq i).toQ : ℝ) - ((L2583Lo i).toQ : ℝ) ≤ ((L2583Wq i).toQ : ℝ) := by
  intro i
  have h : (L2583Cq i).toQ - (L2583Lo i).toQ ≤ (L2583Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2583Hwhi : ∀ i, ((L2583Hi i).toQ : ℝ) - ((L2583Cq i).toQ : ℝ) ≤ ((L2583Wq i).toQ : ℝ) := by
  intro i
  have h : (L2583Hi i).toQ - (L2583Cq i).toQ ≤ (L2583Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2583Ctx : NLCtx L2583Cert :=
  mkCtx L2583Cert L2583Hlo L2583Hhi L2583Hwlo L2583Hwhi

/-- **The packed terminal accepts `L2583`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2583Term : pCheckTerm L2583W L2583Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2583TermPos : ∀ x ∈ L2583Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2583Ctx) L2583W_le L2583W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2583Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2583Shape pshapes_len)
    L2583Shape hpos hfoldPS L2583Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2583Bank {x : Fin 6 → ℝ} (hx : x ∈ L2583Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2583TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2584 -/

def L2584Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2584Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2584Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2584Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2584Cert : NLICert6 := mkRad2Cert L2584Lo L2584Hi L2584Cq L2584Wq

def L2584W : Fin 6 → PInt := rad2W L2584Cert

theorem L2584W_le : ∀ i, (L2584Cert.wq i).toQ ≤ (L2584W i).toQ := rad2W_le _

theorem L2584W_nonneg : ∀ i, 0 ≤ (L2584Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2584Wq i).toQ := by fin_cases i <;> norm_num [L2584Wq, QR.toQ]
  exact h

theorem L2584Shape : L2584Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2584Hlo : ∀ i, ((L2584Lo i).toQ : ℝ) ≤ ((L2584Cq i).toQ : ℝ) := by
  intro i
  have h : (L2584Lo i).toQ ≤ (L2584Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2584Hhi : ∀ i, ((L2584Cq i).toQ : ℝ) ≤ ((L2584Hi i).toQ : ℝ) := by
  intro i
  have h : (L2584Cq i).toQ ≤ (L2584Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2584Hwlo : ∀ i, ((L2584Cq i).toQ : ℝ) - ((L2584Lo i).toQ : ℝ) ≤ ((L2584Wq i).toQ : ℝ) := by
  intro i
  have h : (L2584Cq i).toQ - (L2584Lo i).toQ ≤ (L2584Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2584Hwhi : ∀ i, ((L2584Hi i).toQ : ℝ) - ((L2584Cq i).toQ : ℝ) ≤ ((L2584Wq i).toQ : ℝ) := by
  intro i
  have h : (L2584Hi i).toQ - (L2584Cq i).toQ ≤ (L2584Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2584Ctx : NLCtx L2584Cert :=
  mkCtx L2584Cert L2584Hlo L2584Hhi L2584Hwlo L2584Hwhi

/-- **The packed terminal accepts `L2584`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2584Term : pCheckTerm L2584W L2584Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2584TermPos : ∀ x ∈ L2584Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2584Ctx) L2584W_le L2584W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2584Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2584Shape pshapes_len)
    L2584Shape hpos hfoldPS L2584Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2584Bank {x : Fin 6 → ℝ} (hx : x ∈ L2584Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2584TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2585 -/

def L2585Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2585Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2585Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2585Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2585Cert : NLICert6 := mkRad2Cert L2585Lo L2585Hi L2585Cq L2585Wq

def L2585W : Fin 6 → PInt := rad2W L2585Cert

theorem L2585W_le : ∀ i, (L2585Cert.wq i).toQ ≤ (L2585W i).toQ := rad2W_le _

theorem L2585W_nonneg : ∀ i, 0 ≤ (L2585Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2585Wq i).toQ := by fin_cases i <;> norm_num [L2585Wq, QR.toQ]
  exact h

theorem L2585Shape : L2585Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2585Hlo : ∀ i, ((L2585Lo i).toQ : ℝ) ≤ ((L2585Cq i).toQ : ℝ) := by
  intro i
  have h : (L2585Lo i).toQ ≤ (L2585Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2585Hhi : ∀ i, ((L2585Cq i).toQ : ℝ) ≤ ((L2585Hi i).toQ : ℝ) := by
  intro i
  have h : (L2585Cq i).toQ ≤ (L2585Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2585Hwlo : ∀ i, ((L2585Cq i).toQ : ℝ) - ((L2585Lo i).toQ : ℝ) ≤ ((L2585Wq i).toQ : ℝ) := by
  intro i
  have h : (L2585Cq i).toQ - (L2585Lo i).toQ ≤ (L2585Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2585Hwhi : ∀ i, ((L2585Hi i).toQ : ℝ) - ((L2585Cq i).toQ : ℝ) ≤ ((L2585Wq i).toQ : ℝ) := by
  intro i
  have h : (L2585Hi i).toQ - (L2585Cq i).toQ ≤ (L2585Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2585Ctx : NLCtx L2585Cert :=
  mkCtx L2585Cert L2585Hlo L2585Hhi L2585Hwlo L2585Hwhi

/-- **The packed terminal accepts `L2585`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2585Term : pCheckTerm L2585W L2585Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2585TermPos : ∀ x ∈ L2585Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2585Ctx) L2585W_le L2585W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2585Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2585Shape pshapes_len)
    L2585Shape hpos hfoldPS L2585Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2585Bank {x : Fin 6 → ℝ} (hx : x ∈ L2585Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2585TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2586 -/

def L2586Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2586Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2586Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2586Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2586Cert : NLICert6 := mkRad2Cert L2586Lo L2586Hi L2586Cq L2586Wq

def L2586W : Fin 6 → PInt := rad2W L2586Cert

theorem L2586W_le : ∀ i, (L2586Cert.wq i).toQ ≤ (L2586W i).toQ := rad2W_le _

theorem L2586W_nonneg : ∀ i, 0 ≤ (L2586Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2586Wq i).toQ := by fin_cases i <;> norm_num [L2586Wq, QR.toQ]
  exact h

theorem L2586Shape : L2586Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2586Hlo : ∀ i, ((L2586Lo i).toQ : ℝ) ≤ ((L2586Cq i).toQ : ℝ) := by
  intro i
  have h : (L2586Lo i).toQ ≤ (L2586Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2586Hhi : ∀ i, ((L2586Cq i).toQ : ℝ) ≤ ((L2586Hi i).toQ : ℝ) := by
  intro i
  have h : (L2586Cq i).toQ ≤ (L2586Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2586Hwlo : ∀ i, ((L2586Cq i).toQ : ℝ) - ((L2586Lo i).toQ : ℝ) ≤ ((L2586Wq i).toQ : ℝ) := by
  intro i
  have h : (L2586Cq i).toQ - (L2586Lo i).toQ ≤ (L2586Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2586Hwhi : ∀ i, ((L2586Hi i).toQ : ℝ) - ((L2586Cq i).toQ : ℝ) ≤ ((L2586Wq i).toQ : ℝ) := by
  intro i
  have h : (L2586Hi i).toQ - (L2586Cq i).toQ ≤ (L2586Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2586Ctx : NLCtx L2586Cert :=
  mkCtx L2586Cert L2586Hlo L2586Hhi L2586Hwlo L2586Hwhi

/-- **The packed terminal accepts `L2586`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2586Term : pCheckTerm L2586W L2586Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2586TermPos : ∀ x ∈ L2586Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2586Ctx) L2586W_le L2586W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2586Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2586Shape pshapes_len)
    L2586Shape hpos hfoldPS L2586Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2586Bank {x : Fin 6 → ℝ} (hx : x ∈ L2586Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2586TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2587 -/

def L2587Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2587Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2587Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2587Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2587Cert : NLICert6 := mkRad2Cert L2587Lo L2587Hi L2587Cq L2587Wq

def L2587W : Fin 6 → PInt := rad2W L2587Cert

theorem L2587W_le : ∀ i, (L2587Cert.wq i).toQ ≤ (L2587W i).toQ := rad2W_le _

theorem L2587W_nonneg : ∀ i, 0 ≤ (L2587Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2587Wq i).toQ := by fin_cases i <;> norm_num [L2587Wq, QR.toQ]
  exact h

theorem L2587Shape : L2587Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2587Hlo : ∀ i, ((L2587Lo i).toQ : ℝ) ≤ ((L2587Cq i).toQ : ℝ) := by
  intro i
  have h : (L2587Lo i).toQ ≤ (L2587Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2587Hhi : ∀ i, ((L2587Cq i).toQ : ℝ) ≤ ((L2587Hi i).toQ : ℝ) := by
  intro i
  have h : (L2587Cq i).toQ ≤ (L2587Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2587Hwlo : ∀ i, ((L2587Cq i).toQ : ℝ) - ((L2587Lo i).toQ : ℝ) ≤ ((L2587Wq i).toQ : ℝ) := by
  intro i
  have h : (L2587Cq i).toQ - (L2587Lo i).toQ ≤ (L2587Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2587Hwhi : ∀ i, ((L2587Hi i).toQ : ℝ) - ((L2587Cq i).toQ : ℝ) ≤ ((L2587Wq i).toQ : ℝ) := by
  intro i
  have h : (L2587Hi i).toQ - (L2587Cq i).toQ ≤ (L2587Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2587Ctx : NLCtx L2587Cert :=
  mkCtx L2587Cert L2587Hlo L2587Hhi L2587Hwlo L2587Hwhi

/-- **The packed terminal accepts `L2587`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2587Term : pCheckTerm L2587W L2587Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2587TermPos : ∀ x ∈ L2587Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2587Ctx) L2587W_le L2587W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2587Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2587Shape pshapes_len)
    L2587Shape hpos hfoldPS L2587Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2587Bank {x : Fin 6 → ℝ} (hx : x ∈ L2587Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2587TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2588 -/

def L2588Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2588Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2588Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(231867 : Int), 99999⟩]
def L2588Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2588Cert : NLICert6 := mkRad2Cert L2588Lo L2588Hi L2588Cq L2588Wq

def L2588W : Fin 6 → PInt := rad2W L2588Cert

theorem L2588W_le : ∀ i, (L2588Cert.wq i).toQ ≤ (L2588W i).toQ := rad2W_le _

theorem L2588W_nonneg : ∀ i, 0 ≤ (L2588Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2588Wq i).toQ := by fin_cases i <;> norm_num [L2588Wq, QR.toQ]
  exact h

theorem L2588Shape : L2588Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2588Hlo : ∀ i, ((L2588Lo i).toQ : ℝ) ≤ ((L2588Cq i).toQ : ℝ) := by
  intro i
  have h : (L2588Lo i).toQ ≤ (L2588Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2588Hhi : ∀ i, ((L2588Cq i).toQ : ℝ) ≤ ((L2588Hi i).toQ : ℝ) := by
  intro i
  have h : (L2588Cq i).toQ ≤ (L2588Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2588Hwlo : ∀ i, ((L2588Cq i).toQ : ℝ) - ((L2588Lo i).toQ : ℝ) ≤ ((L2588Wq i).toQ : ℝ) := by
  intro i
  have h : (L2588Cq i).toQ - (L2588Lo i).toQ ≤ (L2588Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2588Hwhi : ∀ i, ((L2588Hi i).toQ : ℝ) - ((L2588Cq i).toQ : ℝ) ≤ ((L2588Wq i).toQ : ℝ) := by
  intro i
  have h : (L2588Hi i).toQ - (L2588Cq i).toQ ≤ (L2588Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2588Ctx : NLCtx L2588Cert :=
  mkCtx L2588Cert L2588Hlo L2588Hhi L2588Hwlo L2588Hwhi

/-- **The packed terminal accepts `L2588`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2588Term : pCheckTerm L2588W L2588Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2588TermPos : ∀ x ∈ L2588Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2588Ctx) L2588W_le L2588W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2588Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2588Shape pshapes_len)
    L2588Shape hpos hfoldPS L2588Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2588Bank {x : Fin 6 → ℝ} (hx : x ∈ L2588Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2588TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2589 -/

def L2589Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2589Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2589Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2589Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2589Cert : NLICert6 := mkRad2Cert L2589Lo L2589Hi L2589Cq L2589Wq

def L2589W : Fin 6 → PInt := rad2W L2589Cert

theorem L2589W_le : ∀ i, (L2589Cert.wq i).toQ ≤ (L2589W i).toQ := rad2W_le _

theorem L2589W_nonneg : ∀ i, 0 ≤ (L2589Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2589Wq i).toQ := by fin_cases i <;> norm_num [L2589Wq, QR.toQ]
  exact h

theorem L2589Shape : L2589Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2589Hlo : ∀ i, ((L2589Lo i).toQ : ℝ) ≤ ((L2589Cq i).toQ : ℝ) := by
  intro i
  have h : (L2589Lo i).toQ ≤ (L2589Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2589Hhi : ∀ i, ((L2589Cq i).toQ : ℝ) ≤ ((L2589Hi i).toQ : ℝ) := by
  intro i
  have h : (L2589Cq i).toQ ≤ (L2589Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2589Hwlo : ∀ i, ((L2589Cq i).toQ : ℝ) - ((L2589Lo i).toQ : ℝ) ≤ ((L2589Wq i).toQ : ℝ) := by
  intro i
  have h : (L2589Cq i).toQ - (L2589Lo i).toQ ≤ (L2589Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2589Hwhi : ∀ i, ((L2589Hi i).toQ : ℝ) - ((L2589Cq i).toQ : ℝ) ≤ ((L2589Wq i).toQ : ℝ) := by
  intro i
  have h : (L2589Hi i).toQ - (L2589Cq i).toQ ≤ (L2589Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2589Ctx : NLCtx L2589Cert :=
  mkCtx L2589Cert L2589Hlo L2589Hhi L2589Hwlo L2589Hwhi

/-- **The packed terminal accepts `L2589`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2589Term : pCheckTerm L2589W L2589Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2589TermPos : ∀ x ∈ L2589Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2589Ctx) L2589W_le L2589W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2589Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2589Shape pshapes_len)
    L2589Shape hpos hfoldPS L2589Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2589Bank {x : Fin 6 → ℝ} (hx : x ∈ L2589Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2589TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2590 -/

def L2590Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2590Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2590Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2590Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2590Cert : NLICert6 := mkRad2Cert L2590Lo L2590Hi L2590Cq L2590Wq

def L2590W : Fin 6 → PInt := rad2W L2590Cert

theorem L2590W_le : ∀ i, (L2590Cert.wq i).toQ ≤ (L2590W i).toQ := rad2W_le _

theorem L2590W_nonneg : ∀ i, 0 ≤ (L2590Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2590Wq i).toQ := by fin_cases i <;> norm_num [L2590Wq, QR.toQ]
  exact h

theorem L2590Shape : L2590Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2590Hlo : ∀ i, ((L2590Lo i).toQ : ℝ) ≤ ((L2590Cq i).toQ : ℝ) := by
  intro i
  have h : (L2590Lo i).toQ ≤ (L2590Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2590Hhi : ∀ i, ((L2590Cq i).toQ : ℝ) ≤ ((L2590Hi i).toQ : ℝ) := by
  intro i
  have h : (L2590Cq i).toQ ≤ (L2590Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2590Hwlo : ∀ i, ((L2590Cq i).toQ : ℝ) - ((L2590Lo i).toQ : ℝ) ≤ ((L2590Wq i).toQ : ℝ) := by
  intro i
  have h : (L2590Cq i).toQ - (L2590Lo i).toQ ≤ (L2590Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2590Hwhi : ∀ i, ((L2590Hi i).toQ : ℝ) - ((L2590Cq i).toQ : ℝ) ≤ ((L2590Wq i).toQ : ℝ) := by
  intro i
  have h : (L2590Hi i).toQ - (L2590Cq i).toQ ≤ (L2590Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2590Ctx : NLCtx L2590Cert :=
  mkCtx L2590Cert L2590Hlo L2590Hhi L2590Hwlo L2590Hwhi

/-- **The packed terminal accepts `L2590`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2590Term : pCheckTerm L2590W L2590Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2590TermPos : ∀ x ∈ L2590Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2590Ctx) L2590W_le L2590W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2590Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2590Shape pshapes_len)
    L2590Shape hpos hfoldPS L2590Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2590Bank {x : Fin 6 → ℝ} (hx : x ∈ L2590Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2590TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2591 -/

def L2591Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2591Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2591Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2591Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2591Cert : NLICert6 := mkRad2Cert L2591Lo L2591Hi L2591Cq L2591Wq

def L2591W : Fin 6 → PInt := rad2W L2591Cert

theorem L2591W_le : ∀ i, (L2591Cert.wq i).toQ ≤ (L2591W i).toQ := rad2W_le _

theorem L2591W_nonneg : ∀ i, 0 ≤ (L2591Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2591Wq i).toQ := by fin_cases i <;> norm_num [L2591Wq, QR.toQ]
  exact h

theorem L2591Shape : L2591Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2591Hlo : ∀ i, ((L2591Lo i).toQ : ℝ) ≤ ((L2591Cq i).toQ : ℝ) := by
  intro i
  have h : (L2591Lo i).toQ ≤ (L2591Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2591Hhi : ∀ i, ((L2591Cq i).toQ : ℝ) ≤ ((L2591Hi i).toQ : ℝ) := by
  intro i
  have h : (L2591Cq i).toQ ≤ (L2591Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2591Hwlo : ∀ i, ((L2591Cq i).toQ : ℝ) - ((L2591Lo i).toQ : ℝ) ≤ ((L2591Wq i).toQ : ℝ) := by
  intro i
  have h : (L2591Cq i).toQ - (L2591Lo i).toQ ≤ (L2591Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2591Hwhi : ∀ i, ((L2591Hi i).toQ : ℝ) - ((L2591Cq i).toQ : ℝ) ≤ ((L2591Wq i).toQ : ℝ) := by
  intro i
  have h : (L2591Hi i).toQ - (L2591Cq i).toQ ≤ (L2591Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2591Ctx : NLCtx L2591Cert :=
  mkCtx L2591Cert L2591Hlo L2591Hhi L2591Hwlo L2591Hwhi

/-- **The packed terminal accepts `L2591`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2591Term : pCheckTerm L2591W L2591Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2591TermPos : ∀ x ∈ L2591Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2591Ctx) L2591W_le L2591W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2591Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2591Shape pshapes_len)
    L2591Shape hpos hfoldPS L2591Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2591Bank {x : Fin 6 → ℝ} (hx : x ∈ L2591Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2591TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
