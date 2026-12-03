/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_155 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2480 -/

def L2480Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2480Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2480Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2480Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2480Cert : NLICert6 := mkRad2Cert L2480Lo L2480Hi L2480Cq L2480Wq

def L2480W : Fin 6 → PInt := rad2W L2480Cert

theorem L2480W_le : ∀ i, (L2480Cert.wq i).toQ ≤ (L2480W i).toQ := rad2W_le _

theorem L2480W_nonneg : ∀ i, 0 ≤ (L2480Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2480Wq i).toQ := by fin_cases i <;> norm_num [L2480Wq, QR.toQ]
  exact h

theorem L2480Shape : L2480Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2480Hlo : ∀ i, ((L2480Lo i).toQ : ℝ) ≤ ((L2480Cq i).toQ : ℝ) := by
  intro i
  have h : (L2480Lo i).toQ ≤ (L2480Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2480Hhi : ∀ i, ((L2480Cq i).toQ : ℝ) ≤ ((L2480Hi i).toQ : ℝ) := by
  intro i
  have h : (L2480Cq i).toQ ≤ (L2480Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2480Hwlo : ∀ i, ((L2480Cq i).toQ : ℝ) - ((L2480Lo i).toQ : ℝ) ≤ ((L2480Wq i).toQ : ℝ) := by
  intro i
  have h : (L2480Cq i).toQ - (L2480Lo i).toQ ≤ (L2480Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2480Hwhi : ∀ i, ((L2480Hi i).toQ : ℝ) - ((L2480Cq i).toQ : ℝ) ≤ ((L2480Wq i).toQ : ℝ) := by
  intro i
  have h : (L2480Hi i).toQ - (L2480Cq i).toQ ≤ (L2480Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2480Ctx : NLCtx L2480Cert :=
  mkCtx L2480Cert L2480Hlo L2480Hhi L2480Hwlo L2480Hwhi

/-- **The packed terminal accepts `L2480`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2480Term : pCheckTerm L2480W L2480Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2480TermPos : ∀ x ∈ L2480Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2480Ctx) L2480W_le L2480W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2480Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2480Shape pshapes_len)
    L2480Shape hpos hfoldPS L2480Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2480Bank {x : Fin 6 → ℝ} (hx : x ∈ L2480Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2480TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2481 -/

def L2481Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2481Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2481Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2481Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2481Cert : NLICert6 := mkRad2Cert L2481Lo L2481Hi L2481Cq L2481Wq

def L2481W : Fin 6 → PInt := rad2W L2481Cert

theorem L2481W_le : ∀ i, (L2481Cert.wq i).toQ ≤ (L2481W i).toQ := rad2W_le _

theorem L2481W_nonneg : ∀ i, 0 ≤ (L2481Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2481Wq i).toQ := by fin_cases i <;> norm_num [L2481Wq, QR.toQ]
  exact h

theorem L2481Shape : L2481Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2481Hlo : ∀ i, ((L2481Lo i).toQ : ℝ) ≤ ((L2481Cq i).toQ : ℝ) := by
  intro i
  have h : (L2481Lo i).toQ ≤ (L2481Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2481Hhi : ∀ i, ((L2481Cq i).toQ : ℝ) ≤ ((L2481Hi i).toQ : ℝ) := by
  intro i
  have h : (L2481Cq i).toQ ≤ (L2481Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2481Hwlo : ∀ i, ((L2481Cq i).toQ : ℝ) - ((L2481Lo i).toQ : ℝ) ≤ ((L2481Wq i).toQ : ℝ) := by
  intro i
  have h : (L2481Cq i).toQ - (L2481Lo i).toQ ≤ (L2481Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2481Hwhi : ∀ i, ((L2481Hi i).toQ : ℝ) - ((L2481Cq i).toQ : ℝ) ≤ ((L2481Wq i).toQ : ℝ) := by
  intro i
  have h : (L2481Hi i).toQ - (L2481Cq i).toQ ≤ (L2481Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2481Ctx : NLCtx L2481Cert :=
  mkCtx L2481Cert L2481Hlo L2481Hhi L2481Hwlo L2481Hwhi

/-- **The packed terminal accepts `L2481`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2481Term : pCheckTerm L2481W L2481Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2481TermPos : ∀ x ∈ L2481Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2481Ctx) L2481W_le L2481W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2481Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2481Shape pshapes_len)
    L2481Shape hpos hfoldPS L2481Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2481Bank {x : Fin 6 → ℝ} (hx : x ∈ L2481Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2481TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2482 -/

def L2482Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2482Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2482Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2482Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2482Cert : NLICert6 := mkRad2Cert L2482Lo L2482Hi L2482Cq L2482Wq

def L2482W : Fin 6 → PInt := rad2W L2482Cert

theorem L2482W_le : ∀ i, (L2482Cert.wq i).toQ ≤ (L2482W i).toQ := rad2W_le _

theorem L2482W_nonneg : ∀ i, 0 ≤ (L2482Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2482Wq i).toQ := by fin_cases i <;> norm_num [L2482Wq, QR.toQ]
  exact h

theorem L2482Shape : L2482Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2482Hlo : ∀ i, ((L2482Lo i).toQ : ℝ) ≤ ((L2482Cq i).toQ : ℝ) := by
  intro i
  have h : (L2482Lo i).toQ ≤ (L2482Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2482Hhi : ∀ i, ((L2482Cq i).toQ : ℝ) ≤ ((L2482Hi i).toQ : ℝ) := by
  intro i
  have h : (L2482Cq i).toQ ≤ (L2482Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2482Hwlo : ∀ i, ((L2482Cq i).toQ : ℝ) - ((L2482Lo i).toQ : ℝ) ≤ ((L2482Wq i).toQ : ℝ) := by
  intro i
  have h : (L2482Cq i).toQ - (L2482Lo i).toQ ≤ (L2482Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2482Hwhi : ∀ i, ((L2482Hi i).toQ : ℝ) - ((L2482Cq i).toQ : ℝ) ≤ ((L2482Wq i).toQ : ℝ) := by
  intro i
  have h : (L2482Hi i).toQ - (L2482Cq i).toQ ≤ (L2482Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2482Ctx : NLCtx L2482Cert :=
  mkCtx L2482Cert L2482Hlo L2482Hhi L2482Hwlo L2482Hwhi

/-- **The packed terminal accepts `L2482`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2482Term : pCheckTerm L2482W L2482Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2482TermPos : ∀ x ∈ L2482Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2482Ctx) L2482W_le L2482W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2482Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2482Shape pshapes_len)
    L2482Shape hpos hfoldPS L2482Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2482Bank {x : Fin 6 → ℝ} (hx : x ∈ L2482Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2482TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2483 -/

def L2483Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2483Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2483Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2483Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2483Cert : NLICert6 := mkRad2Cert L2483Lo L2483Hi L2483Cq L2483Wq

def L2483W : Fin 6 → PInt := rad2W L2483Cert

theorem L2483W_le : ∀ i, (L2483Cert.wq i).toQ ≤ (L2483W i).toQ := rad2W_le _

theorem L2483W_nonneg : ∀ i, 0 ≤ (L2483Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2483Wq i).toQ := by fin_cases i <;> norm_num [L2483Wq, QR.toQ]
  exact h

theorem L2483Shape : L2483Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2483Hlo : ∀ i, ((L2483Lo i).toQ : ℝ) ≤ ((L2483Cq i).toQ : ℝ) := by
  intro i
  have h : (L2483Lo i).toQ ≤ (L2483Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2483Hhi : ∀ i, ((L2483Cq i).toQ : ℝ) ≤ ((L2483Hi i).toQ : ℝ) := by
  intro i
  have h : (L2483Cq i).toQ ≤ (L2483Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2483Hwlo : ∀ i, ((L2483Cq i).toQ : ℝ) - ((L2483Lo i).toQ : ℝ) ≤ ((L2483Wq i).toQ : ℝ) := by
  intro i
  have h : (L2483Cq i).toQ - (L2483Lo i).toQ ≤ (L2483Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2483Hwhi : ∀ i, ((L2483Hi i).toQ : ℝ) - ((L2483Cq i).toQ : ℝ) ≤ ((L2483Wq i).toQ : ℝ) := by
  intro i
  have h : (L2483Hi i).toQ - (L2483Cq i).toQ ≤ (L2483Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2483Ctx : NLCtx L2483Cert :=
  mkCtx L2483Cert L2483Hlo L2483Hhi L2483Hwlo L2483Hwhi

/-- **The packed terminal accepts `L2483`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2483Term : pCheckTerm L2483W L2483Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2483TermPos : ∀ x ∈ L2483Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2483Ctx) L2483W_le L2483W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2483Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2483Shape pshapes_len)
    L2483Shape hpos hfoldPS L2483Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2483Bank {x : Fin 6 → ℝ} (hx : x ∈ L2483Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2483TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2484 -/

def L2484Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2484Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2484Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2484Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2484Cert : NLICert6 := mkRad2Cert L2484Lo L2484Hi L2484Cq L2484Wq

def L2484W : Fin 6 → PInt := rad2W L2484Cert

theorem L2484W_le : ∀ i, (L2484Cert.wq i).toQ ≤ (L2484W i).toQ := rad2W_le _

theorem L2484W_nonneg : ∀ i, 0 ≤ (L2484Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2484Wq i).toQ := by fin_cases i <;> norm_num [L2484Wq, QR.toQ]
  exact h

theorem L2484Shape : L2484Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2484Hlo : ∀ i, ((L2484Lo i).toQ : ℝ) ≤ ((L2484Cq i).toQ : ℝ) := by
  intro i
  have h : (L2484Lo i).toQ ≤ (L2484Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2484Hhi : ∀ i, ((L2484Cq i).toQ : ℝ) ≤ ((L2484Hi i).toQ : ℝ) := by
  intro i
  have h : (L2484Cq i).toQ ≤ (L2484Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2484Hwlo : ∀ i, ((L2484Cq i).toQ : ℝ) - ((L2484Lo i).toQ : ℝ) ≤ ((L2484Wq i).toQ : ℝ) := by
  intro i
  have h : (L2484Cq i).toQ - (L2484Lo i).toQ ≤ (L2484Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2484Hwhi : ∀ i, ((L2484Hi i).toQ : ℝ) - ((L2484Cq i).toQ : ℝ) ≤ ((L2484Wq i).toQ : ℝ) := by
  intro i
  have h : (L2484Hi i).toQ - (L2484Cq i).toQ ≤ (L2484Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2484Ctx : NLCtx L2484Cert :=
  mkCtx L2484Cert L2484Hlo L2484Hhi L2484Hwlo L2484Hwhi

/-- **The packed terminal accepts `L2484`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2484Term : pCheckTerm L2484W L2484Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2484TermPos : ∀ x ∈ L2484Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2484Ctx) L2484W_le L2484W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2484Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2484Shape pshapes_len)
    L2484Shape hpos hfoldPS L2484Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2484Bank {x : Fin 6 → ℝ} (hx : x ∈ L2484Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2484TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2485 -/

def L2485Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2485Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2485Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2485Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2485Cert : NLICert6 := mkRad2Cert L2485Lo L2485Hi L2485Cq L2485Wq

def L2485W : Fin 6 → PInt := rad2W L2485Cert

theorem L2485W_le : ∀ i, (L2485Cert.wq i).toQ ≤ (L2485W i).toQ := rad2W_le _

theorem L2485W_nonneg : ∀ i, 0 ≤ (L2485Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2485Wq i).toQ := by fin_cases i <;> norm_num [L2485Wq, QR.toQ]
  exact h

theorem L2485Shape : L2485Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2485Hlo : ∀ i, ((L2485Lo i).toQ : ℝ) ≤ ((L2485Cq i).toQ : ℝ) := by
  intro i
  have h : (L2485Lo i).toQ ≤ (L2485Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2485Hhi : ∀ i, ((L2485Cq i).toQ : ℝ) ≤ ((L2485Hi i).toQ : ℝ) := by
  intro i
  have h : (L2485Cq i).toQ ≤ (L2485Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2485Hwlo : ∀ i, ((L2485Cq i).toQ : ℝ) - ((L2485Lo i).toQ : ℝ) ≤ ((L2485Wq i).toQ : ℝ) := by
  intro i
  have h : (L2485Cq i).toQ - (L2485Lo i).toQ ≤ (L2485Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2485Hwhi : ∀ i, ((L2485Hi i).toQ : ℝ) - ((L2485Cq i).toQ : ℝ) ≤ ((L2485Wq i).toQ : ℝ) := by
  intro i
  have h : (L2485Hi i).toQ - (L2485Cq i).toQ ≤ (L2485Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2485Ctx : NLCtx L2485Cert :=
  mkCtx L2485Cert L2485Hlo L2485Hhi L2485Hwlo L2485Hwhi

/-- **The packed terminal accepts `L2485`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2485Term : pCheckTerm L2485W L2485Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2485TermPos : ∀ x ∈ L2485Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2485Ctx) L2485W_le L2485W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2485Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2485Shape pshapes_len)
    L2485Shape hpos hfoldPS L2485Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2485Bank {x : Fin 6 → ℝ} (hx : x ∈ L2485Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2485TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2486 -/

def L2486Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2486Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2486Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2486Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2486Cert : NLICert6 := mkRad2Cert L2486Lo L2486Hi L2486Cq L2486Wq

def L2486W : Fin 6 → PInt := rad2W L2486Cert

theorem L2486W_le : ∀ i, (L2486Cert.wq i).toQ ≤ (L2486W i).toQ := rad2W_le _

theorem L2486W_nonneg : ∀ i, 0 ≤ (L2486Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2486Wq i).toQ := by fin_cases i <;> norm_num [L2486Wq, QR.toQ]
  exact h

theorem L2486Shape : L2486Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2486Hlo : ∀ i, ((L2486Lo i).toQ : ℝ) ≤ ((L2486Cq i).toQ : ℝ) := by
  intro i
  have h : (L2486Lo i).toQ ≤ (L2486Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2486Hhi : ∀ i, ((L2486Cq i).toQ : ℝ) ≤ ((L2486Hi i).toQ : ℝ) := by
  intro i
  have h : (L2486Cq i).toQ ≤ (L2486Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2486Hwlo : ∀ i, ((L2486Cq i).toQ : ℝ) - ((L2486Lo i).toQ : ℝ) ≤ ((L2486Wq i).toQ : ℝ) := by
  intro i
  have h : (L2486Cq i).toQ - (L2486Lo i).toQ ≤ (L2486Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2486Hwhi : ∀ i, ((L2486Hi i).toQ : ℝ) - ((L2486Cq i).toQ : ℝ) ≤ ((L2486Wq i).toQ : ℝ) := by
  intro i
  have h : (L2486Hi i).toQ - (L2486Cq i).toQ ≤ (L2486Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2486Ctx : NLCtx L2486Cert :=
  mkCtx L2486Cert L2486Hlo L2486Hhi L2486Hwlo L2486Hwhi

/-- **The packed terminal accepts `L2486`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2486Term : pCheckTerm L2486W L2486Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2486TermPos : ∀ x ∈ L2486Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2486Ctx) L2486W_le L2486W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2486Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2486Shape pshapes_len)
    L2486Shape hpos hfoldPS L2486Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2486Bank {x : Fin 6 → ℝ} (hx : x ∈ L2486Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2486TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2487 -/

def L2487Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2487Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2487Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2487Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2487Cert : NLICert6 := mkRad2Cert L2487Lo L2487Hi L2487Cq L2487Wq

def L2487W : Fin 6 → PInt := rad2W L2487Cert

theorem L2487W_le : ∀ i, (L2487Cert.wq i).toQ ≤ (L2487W i).toQ := rad2W_le _

theorem L2487W_nonneg : ∀ i, 0 ≤ (L2487Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2487Wq i).toQ := by fin_cases i <;> norm_num [L2487Wq, QR.toQ]
  exact h

theorem L2487Shape : L2487Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2487Hlo : ∀ i, ((L2487Lo i).toQ : ℝ) ≤ ((L2487Cq i).toQ : ℝ) := by
  intro i
  have h : (L2487Lo i).toQ ≤ (L2487Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2487Hhi : ∀ i, ((L2487Cq i).toQ : ℝ) ≤ ((L2487Hi i).toQ : ℝ) := by
  intro i
  have h : (L2487Cq i).toQ ≤ (L2487Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2487Hwlo : ∀ i, ((L2487Cq i).toQ : ℝ) - ((L2487Lo i).toQ : ℝ) ≤ ((L2487Wq i).toQ : ℝ) := by
  intro i
  have h : (L2487Cq i).toQ - (L2487Lo i).toQ ≤ (L2487Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2487Hwhi : ∀ i, ((L2487Hi i).toQ : ℝ) - ((L2487Cq i).toQ : ℝ) ≤ ((L2487Wq i).toQ : ℝ) := by
  intro i
  have h : (L2487Hi i).toQ - (L2487Cq i).toQ ≤ (L2487Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2487Ctx : NLCtx L2487Cert :=
  mkCtx L2487Cert L2487Hlo L2487Hhi L2487Hwlo L2487Hwhi

/-- **The packed terminal accepts `L2487`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2487Term : pCheckTerm L2487W L2487Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2487TermPos : ∀ x ∈ L2487Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2487Ctx) L2487W_le L2487W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2487Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2487Shape pshapes_len)
    L2487Shape hpos hfoldPS L2487Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2487Bank {x : Fin 6 → ℝ} (hx : x ∈ L2487Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2487TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2488 -/

def L2488Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2488Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2488Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2488Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2488Cert : NLICert6 := mkRad2Cert L2488Lo L2488Hi L2488Cq L2488Wq

def L2488W : Fin 6 → PInt := rad2W L2488Cert

theorem L2488W_le : ∀ i, (L2488Cert.wq i).toQ ≤ (L2488W i).toQ := rad2W_le _

theorem L2488W_nonneg : ∀ i, 0 ≤ (L2488Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2488Wq i).toQ := by fin_cases i <;> norm_num [L2488Wq, QR.toQ]
  exact h

theorem L2488Shape : L2488Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2488Hlo : ∀ i, ((L2488Lo i).toQ : ℝ) ≤ ((L2488Cq i).toQ : ℝ) := by
  intro i
  have h : (L2488Lo i).toQ ≤ (L2488Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2488Hhi : ∀ i, ((L2488Cq i).toQ : ℝ) ≤ ((L2488Hi i).toQ : ℝ) := by
  intro i
  have h : (L2488Cq i).toQ ≤ (L2488Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2488Hwlo : ∀ i, ((L2488Cq i).toQ : ℝ) - ((L2488Lo i).toQ : ℝ) ≤ ((L2488Wq i).toQ : ℝ) := by
  intro i
  have h : (L2488Cq i).toQ - (L2488Lo i).toQ ≤ (L2488Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2488Hwhi : ∀ i, ((L2488Hi i).toQ : ℝ) - ((L2488Cq i).toQ : ℝ) ≤ ((L2488Wq i).toQ : ℝ) := by
  intro i
  have h : (L2488Hi i).toQ - (L2488Cq i).toQ ≤ (L2488Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2488Ctx : NLCtx L2488Cert :=
  mkCtx L2488Cert L2488Hlo L2488Hhi L2488Hwlo L2488Hwhi

/-- **The packed terminal accepts `L2488`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2488Term : pCheckTerm L2488W L2488Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2488TermPos : ∀ x ∈ L2488Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2488Ctx) L2488W_le L2488W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2488Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2488Shape pshapes_len)
    L2488Shape hpos hfoldPS L2488Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2488Bank {x : Fin 6 → ℝ} (hx : x ∈ L2488Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2488TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2489 -/

def L2489Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2489Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2489Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2489Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2489Cert : NLICert6 := mkRad2Cert L2489Lo L2489Hi L2489Cq L2489Wq

def L2489W : Fin 6 → PInt := rad2W L2489Cert

theorem L2489W_le : ∀ i, (L2489Cert.wq i).toQ ≤ (L2489W i).toQ := rad2W_le _

theorem L2489W_nonneg : ∀ i, 0 ≤ (L2489Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2489Wq i).toQ := by fin_cases i <;> norm_num [L2489Wq, QR.toQ]
  exact h

theorem L2489Shape : L2489Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2489Hlo : ∀ i, ((L2489Lo i).toQ : ℝ) ≤ ((L2489Cq i).toQ : ℝ) := by
  intro i
  have h : (L2489Lo i).toQ ≤ (L2489Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2489Hhi : ∀ i, ((L2489Cq i).toQ : ℝ) ≤ ((L2489Hi i).toQ : ℝ) := by
  intro i
  have h : (L2489Cq i).toQ ≤ (L2489Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2489Hwlo : ∀ i, ((L2489Cq i).toQ : ℝ) - ((L2489Lo i).toQ : ℝ) ≤ ((L2489Wq i).toQ : ℝ) := by
  intro i
  have h : (L2489Cq i).toQ - (L2489Lo i).toQ ≤ (L2489Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2489Hwhi : ∀ i, ((L2489Hi i).toQ : ℝ) - ((L2489Cq i).toQ : ℝ) ≤ ((L2489Wq i).toQ : ℝ) := by
  intro i
  have h : (L2489Hi i).toQ - (L2489Cq i).toQ ≤ (L2489Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2489Ctx : NLCtx L2489Cert :=
  mkCtx L2489Cert L2489Hlo L2489Hhi L2489Hwlo L2489Hwhi

/-- **The packed terminal accepts `L2489`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2489Term : pCheckTerm L2489W L2489Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2489TermPos : ∀ x ∈ L2489Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2489Ctx) L2489W_le L2489W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2489Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2489Shape pshapes_len)
    L2489Shape hpos hfoldPS L2489Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2489Bank {x : Fin 6 → ℝ} (hx : x ∈ L2489Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2489TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2490 -/

def L2490Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2490Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2490Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2490Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2490Cert : NLICert6 := mkRad2Cert L2490Lo L2490Hi L2490Cq L2490Wq

def L2490W : Fin 6 → PInt := rad2W L2490Cert

theorem L2490W_le : ∀ i, (L2490Cert.wq i).toQ ≤ (L2490W i).toQ := rad2W_le _

theorem L2490W_nonneg : ∀ i, 0 ≤ (L2490Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2490Wq i).toQ := by fin_cases i <;> norm_num [L2490Wq, QR.toQ]
  exact h

theorem L2490Shape : L2490Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2490Hlo : ∀ i, ((L2490Lo i).toQ : ℝ) ≤ ((L2490Cq i).toQ : ℝ) := by
  intro i
  have h : (L2490Lo i).toQ ≤ (L2490Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2490Hhi : ∀ i, ((L2490Cq i).toQ : ℝ) ≤ ((L2490Hi i).toQ : ℝ) := by
  intro i
  have h : (L2490Cq i).toQ ≤ (L2490Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2490Hwlo : ∀ i, ((L2490Cq i).toQ : ℝ) - ((L2490Lo i).toQ : ℝ) ≤ ((L2490Wq i).toQ : ℝ) := by
  intro i
  have h : (L2490Cq i).toQ - (L2490Lo i).toQ ≤ (L2490Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2490Hwhi : ∀ i, ((L2490Hi i).toQ : ℝ) - ((L2490Cq i).toQ : ℝ) ≤ ((L2490Wq i).toQ : ℝ) := by
  intro i
  have h : (L2490Hi i).toQ - (L2490Cq i).toQ ≤ (L2490Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2490Ctx : NLCtx L2490Cert :=
  mkCtx L2490Cert L2490Hlo L2490Hhi L2490Hwlo L2490Hwhi

/-- **The packed terminal accepts `L2490`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2490Term : pCheckTerm L2490W L2490Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2490TermPos : ∀ x ∈ L2490Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2490Ctx) L2490W_le L2490W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2490Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2490Shape pshapes_len)
    L2490Shape hpos hfoldPS L2490Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2490Bank {x : Fin 6 → ℝ} (hx : x ∈ L2490Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2490TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2491 -/

def L2491Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2491Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2491Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2491Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2491Cert : NLICert6 := mkRad2Cert L2491Lo L2491Hi L2491Cq L2491Wq

def L2491W : Fin 6 → PInt := rad2W L2491Cert

theorem L2491W_le : ∀ i, (L2491Cert.wq i).toQ ≤ (L2491W i).toQ := rad2W_le _

theorem L2491W_nonneg : ∀ i, 0 ≤ (L2491Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2491Wq i).toQ := by fin_cases i <;> norm_num [L2491Wq, QR.toQ]
  exact h

theorem L2491Shape : L2491Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2491Hlo : ∀ i, ((L2491Lo i).toQ : ℝ) ≤ ((L2491Cq i).toQ : ℝ) := by
  intro i
  have h : (L2491Lo i).toQ ≤ (L2491Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2491Hhi : ∀ i, ((L2491Cq i).toQ : ℝ) ≤ ((L2491Hi i).toQ : ℝ) := by
  intro i
  have h : (L2491Cq i).toQ ≤ (L2491Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2491Hwlo : ∀ i, ((L2491Cq i).toQ : ℝ) - ((L2491Lo i).toQ : ℝ) ≤ ((L2491Wq i).toQ : ℝ) := by
  intro i
  have h : (L2491Cq i).toQ - (L2491Lo i).toQ ≤ (L2491Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2491Hwhi : ∀ i, ((L2491Hi i).toQ : ℝ) - ((L2491Cq i).toQ : ℝ) ≤ ((L2491Wq i).toQ : ℝ) := by
  intro i
  have h : (L2491Hi i).toQ - (L2491Cq i).toQ ≤ (L2491Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2491Ctx : NLCtx L2491Cert :=
  mkCtx L2491Cert L2491Hlo L2491Hhi L2491Hwlo L2491Hwhi

/-- **The packed terminal accepts `L2491`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2491Term : pCheckTerm L2491W L2491Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2491TermPos : ∀ x ∈ L2491Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2491Ctx) L2491W_le L2491W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2491Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2491Shape pshapes_len)
    L2491Shape hpos hfoldPS L2491Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2491Bank {x : Fin 6 → ℝ} (hx : x ∈ L2491Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2491TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2492 -/

def L2492Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2492Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2492Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2492Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2492Cert : NLICert6 := mkRad2Cert L2492Lo L2492Hi L2492Cq L2492Wq

def L2492W : Fin 6 → PInt := rad2W L2492Cert

theorem L2492W_le : ∀ i, (L2492Cert.wq i).toQ ≤ (L2492W i).toQ := rad2W_le _

theorem L2492W_nonneg : ∀ i, 0 ≤ (L2492Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2492Wq i).toQ := by fin_cases i <;> norm_num [L2492Wq, QR.toQ]
  exact h

theorem L2492Shape : L2492Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2492Hlo : ∀ i, ((L2492Lo i).toQ : ℝ) ≤ ((L2492Cq i).toQ : ℝ) := by
  intro i
  have h : (L2492Lo i).toQ ≤ (L2492Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2492Hhi : ∀ i, ((L2492Cq i).toQ : ℝ) ≤ ((L2492Hi i).toQ : ℝ) := by
  intro i
  have h : (L2492Cq i).toQ ≤ (L2492Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2492Hwlo : ∀ i, ((L2492Cq i).toQ : ℝ) - ((L2492Lo i).toQ : ℝ) ≤ ((L2492Wq i).toQ : ℝ) := by
  intro i
  have h : (L2492Cq i).toQ - (L2492Lo i).toQ ≤ (L2492Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2492Hwhi : ∀ i, ((L2492Hi i).toQ : ℝ) - ((L2492Cq i).toQ : ℝ) ≤ ((L2492Wq i).toQ : ℝ) := by
  intro i
  have h : (L2492Hi i).toQ - (L2492Cq i).toQ ≤ (L2492Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2492Ctx : NLCtx L2492Cert :=
  mkCtx L2492Cert L2492Hlo L2492Hhi L2492Hwlo L2492Hwhi

/-- **The packed terminal accepts `L2492`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2492Term : pCheckTerm L2492W L2492Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2492TermPos : ∀ x ∈ L2492Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2492Ctx) L2492W_le L2492W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2492Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2492Shape pshapes_len)
    L2492Shape hpos hfoldPS L2492Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2492Bank {x : Fin 6 → ℝ} (hx : x ∈ L2492Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2492TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2493 -/

def L2493Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2493Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2493Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2493Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2493Cert : NLICert6 := mkRad2Cert L2493Lo L2493Hi L2493Cq L2493Wq

def L2493W : Fin 6 → PInt := rad2W L2493Cert

theorem L2493W_le : ∀ i, (L2493Cert.wq i).toQ ≤ (L2493W i).toQ := rad2W_le _

theorem L2493W_nonneg : ∀ i, 0 ≤ (L2493Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2493Wq i).toQ := by fin_cases i <;> norm_num [L2493Wq, QR.toQ]
  exact h

theorem L2493Shape : L2493Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2493Hlo : ∀ i, ((L2493Lo i).toQ : ℝ) ≤ ((L2493Cq i).toQ : ℝ) := by
  intro i
  have h : (L2493Lo i).toQ ≤ (L2493Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2493Hhi : ∀ i, ((L2493Cq i).toQ : ℝ) ≤ ((L2493Hi i).toQ : ℝ) := by
  intro i
  have h : (L2493Cq i).toQ ≤ (L2493Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2493Hwlo : ∀ i, ((L2493Cq i).toQ : ℝ) - ((L2493Lo i).toQ : ℝ) ≤ ((L2493Wq i).toQ : ℝ) := by
  intro i
  have h : (L2493Cq i).toQ - (L2493Lo i).toQ ≤ (L2493Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2493Hwhi : ∀ i, ((L2493Hi i).toQ : ℝ) - ((L2493Cq i).toQ : ℝ) ≤ ((L2493Wq i).toQ : ℝ) := by
  intro i
  have h : (L2493Hi i).toQ - (L2493Cq i).toQ ≤ (L2493Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2493Ctx : NLCtx L2493Cert :=
  mkCtx L2493Cert L2493Hlo L2493Hhi L2493Hwlo L2493Hwhi

/-- **The packed terminal accepts `L2493`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2493Term : pCheckTerm L2493W L2493Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2493TermPos : ∀ x ∈ L2493Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2493Ctx) L2493W_le L2493W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2493Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2493Shape pshapes_len)
    L2493Shape hpos hfoldPS L2493Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2493Bank {x : Fin 6 → ℝ} (hx : x ∈ L2493Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2493TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2494 -/

def L2494Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2494Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2494Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2494Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2494Cert : NLICert6 := mkRad2Cert L2494Lo L2494Hi L2494Cq L2494Wq

def L2494W : Fin 6 → PInt := rad2W L2494Cert

theorem L2494W_le : ∀ i, (L2494Cert.wq i).toQ ≤ (L2494W i).toQ := rad2W_le _

theorem L2494W_nonneg : ∀ i, 0 ≤ (L2494Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2494Wq i).toQ := by fin_cases i <;> norm_num [L2494Wq, QR.toQ]
  exact h

theorem L2494Shape : L2494Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2494Hlo : ∀ i, ((L2494Lo i).toQ : ℝ) ≤ ((L2494Cq i).toQ : ℝ) := by
  intro i
  have h : (L2494Lo i).toQ ≤ (L2494Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2494Hhi : ∀ i, ((L2494Cq i).toQ : ℝ) ≤ ((L2494Hi i).toQ : ℝ) := by
  intro i
  have h : (L2494Cq i).toQ ≤ (L2494Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2494Hwlo : ∀ i, ((L2494Cq i).toQ : ℝ) - ((L2494Lo i).toQ : ℝ) ≤ ((L2494Wq i).toQ : ℝ) := by
  intro i
  have h : (L2494Cq i).toQ - (L2494Lo i).toQ ≤ (L2494Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2494Hwhi : ∀ i, ((L2494Hi i).toQ : ℝ) - ((L2494Cq i).toQ : ℝ) ≤ ((L2494Wq i).toQ : ℝ) := by
  intro i
  have h : (L2494Hi i).toQ - (L2494Cq i).toQ ≤ (L2494Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2494Ctx : NLCtx L2494Cert :=
  mkCtx L2494Cert L2494Hlo L2494Hhi L2494Hwlo L2494Hwhi

/-- **The packed terminal accepts `L2494`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2494Term : pCheckTerm L2494W L2494Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2494TermPos : ∀ x ∈ L2494Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2494Ctx) L2494W_le L2494W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2494Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2494Shape pshapes_len)
    L2494Shape hpos hfoldPS L2494Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2494Bank {x : Fin 6 → ℝ} (hx : x ∈ L2494Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2494TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2495 -/

def L2495Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2495Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2495Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2495Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2495Cert : NLICert6 := mkRad2Cert L2495Lo L2495Hi L2495Cq L2495Wq

def L2495W : Fin 6 → PInt := rad2W L2495Cert

theorem L2495W_le : ∀ i, (L2495Cert.wq i).toQ ≤ (L2495W i).toQ := rad2W_le _

theorem L2495W_nonneg : ∀ i, 0 ≤ (L2495Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2495Wq i).toQ := by fin_cases i <;> norm_num [L2495Wq, QR.toQ]
  exact h

theorem L2495Shape : L2495Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2495Hlo : ∀ i, ((L2495Lo i).toQ : ℝ) ≤ ((L2495Cq i).toQ : ℝ) := by
  intro i
  have h : (L2495Lo i).toQ ≤ (L2495Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2495Hhi : ∀ i, ((L2495Cq i).toQ : ℝ) ≤ ((L2495Hi i).toQ : ℝ) := by
  intro i
  have h : (L2495Cq i).toQ ≤ (L2495Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2495Hwlo : ∀ i, ((L2495Cq i).toQ : ℝ) - ((L2495Lo i).toQ : ℝ) ≤ ((L2495Wq i).toQ : ℝ) := by
  intro i
  have h : (L2495Cq i).toQ - (L2495Lo i).toQ ≤ (L2495Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2495Hwhi : ∀ i, ((L2495Hi i).toQ : ℝ) - ((L2495Cq i).toQ : ℝ) ≤ ((L2495Wq i).toQ : ℝ) := by
  intro i
  have h : (L2495Hi i).toQ - (L2495Cq i).toQ ≤ (L2495Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2495Ctx : NLCtx L2495Cert :=
  mkCtx L2495Cert L2495Hlo L2495Hhi L2495Hwlo L2495Hwhi

/-- **The packed terminal accepts `L2495`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2495Term : pCheckTerm L2495W L2495Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2495TermPos : ∀ x ∈ L2495Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2495Ctx) L2495W_le L2495W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2495Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2495Shape pshapes_len)
    L2495Shape hpos hfoldPS L2495Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2495Bank {x : Fin 6 → ℝ} (hx : x ∈ L2495Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2495TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
