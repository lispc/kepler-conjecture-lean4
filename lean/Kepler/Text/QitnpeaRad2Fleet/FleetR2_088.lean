/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_088 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1408 -/

def L1408Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(42897 : Int), 19999⟩]
def L1408Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1408Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(431867 : Int), 199999⟩]
def L1408Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1408Cert : NLICert6 := mkRad2Cert L1408Lo L1408Hi L1408Cq L1408Wq

def L1408W : Fin 6 → PInt := rad2W L1408Cert

theorem L1408W_le : ∀ i, (L1408Cert.wq i).toQ ≤ (L1408W i).toQ := rad2W_le _

theorem L1408W_nonneg : ∀ i, 0 ≤ (L1408Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1408Wq i).toQ := by fin_cases i <;> norm_num [L1408Wq, QR.toQ]
  exact h

theorem L1408Shape : L1408Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1408Hlo : ∀ i, ((L1408Lo i).toQ : ℝ) ≤ ((L1408Cq i).toQ : ℝ) := by
  intro i
  have h : (L1408Lo i).toQ ≤ (L1408Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1408Hhi : ∀ i, ((L1408Cq i).toQ : ℝ) ≤ ((L1408Hi i).toQ : ℝ) := by
  intro i
  have h : (L1408Cq i).toQ ≤ (L1408Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1408Hwlo : ∀ i, ((L1408Cq i).toQ : ℝ) - ((L1408Lo i).toQ : ℝ) ≤ ((L1408Wq i).toQ : ℝ) := by
  intro i
  have h : (L1408Cq i).toQ - (L1408Lo i).toQ ≤ (L1408Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1408Hwhi : ∀ i, ((L1408Hi i).toQ : ℝ) - ((L1408Cq i).toQ : ℝ) ≤ ((L1408Wq i).toQ : ℝ) := by
  intro i
  have h : (L1408Hi i).toQ - (L1408Cq i).toQ ≤ (L1408Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1408Ctx : NLCtx L1408Cert :=
  mkCtx L1408Cert L1408Hlo L1408Hhi L1408Hwlo L1408Hwhi

/-- **The packed terminal accepts `L1408`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1408Term : pCheckTerm L1408W L1408Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1408TermPos : ∀ x ∈ L1408Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1408Ctx) L1408W_le L1408W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1408Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1408Shape pshapes_len)
    L1408Shape hpos hfoldPS L1408Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1408Bank {x : Fin 6 → ℝ} (hx : x ∈ L1408Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1408TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1409 -/

def L1409Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1409Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1409Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1409Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1409Cert : NLICert6 := mkRad2Cert L1409Lo L1409Hi L1409Cq L1409Wq

def L1409W : Fin 6 → PInt := rad2W L1409Cert

theorem L1409W_le : ∀ i, (L1409Cert.wq i).toQ ≤ (L1409W i).toQ := rad2W_le _

theorem L1409W_nonneg : ∀ i, 0 ≤ (L1409Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1409Wq i).toQ := by fin_cases i <;> norm_num [L1409Wq, QR.toQ]
  exact h

theorem L1409Shape : L1409Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1409Hlo : ∀ i, ((L1409Lo i).toQ : ℝ) ≤ ((L1409Cq i).toQ : ℝ) := by
  intro i
  have h : (L1409Lo i).toQ ≤ (L1409Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1409Hhi : ∀ i, ((L1409Cq i).toQ : ℝ) ≤ ((L1409Hi i).toQ : ℝ) := by
  intro i
  have h : (L1409Cq i).toQ ≤ (L1409Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1409Hwlo : ∀ i, ((L1409Cq i).toQ : ℝ) - ((L1409Lo i).toQ : ℝ) ≤ ((L1409Wq i).toQ : ℝ) := by
  intro i
  have h : (L1409Cq i).toQ - (L1409Lo i).toQ ≤ (L1409Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1409Hwhi : ∀ i, ((L1409Hi i).toQ : ℝ) - ((L1409Cq i).toQ : ℝ) ≤ ((L1409Wq i).toQ : ℝ) := by
  intro i
  have h : (L1409Hi i).toQ - (L1409Cq i).toQ ≤ (L1409Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1409Ctx : NLCtx L1409Cert :=
  mkCtx L1409Cert L1409Hlo L1409Hhi L1409Hwlo L1409Hwhi

/-- **The packed terminal accepts `L1409`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1409Term : pCheckTerm L1409W L1409Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1409TermPos : ∀ x ∈ L1409Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1409Ctx) L1409W_le L1409W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1409Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1409Shape pshapes_len)
    L1409Shape hpos hfoldPS L1409Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1409Bank {x : Fin 6 → ℝ} (hx : x ∈ L1409Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1409TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1410 -/

def L1410Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(42897 : Int), 19999⟩]
def L1410Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1410Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(431867 : Int), 199999⟩]
def L1410Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1410Cert : NLICert6 := mkRad2Cert L1410Lo L1410Hi L1410Cq L1410Wq

def L1410W : Fin 6 → PInt := rad2W L1410Cert

theorem L1410W_le : ∀ i, (L1410Cert.wq i).toQ ≤ (L1410W i).toQ := rad2W_le _

theorem L1410W_nonneg : ∀ i, 0 ≤ (L1410Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1410Wq i).toQ := by fin_cases i <;> norm_num [L1410Wq, QR.toQ]
  exact h

theorem L1410Shape : L1410Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1410Hlo : ∀ i, ((L1410Lo i).toQ : ℝ) ≤ ((L1410Cq i).toQ : ℝ) := by
  intro i
  have h : (L1410Lo i).toQ ≤ (L1410Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1410Hhi : ∀ i, ((L1410Cq i).toQ : ℝ) ≤ ((L1410Hi i).toQ : ℝ) := by
  intro i
  have h : (L1410Cq i).toQ ≤ (L1410Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1410Hwlo : ∀ i, ((L1410Cq i).toQ : ℝ) - ((L1410Lo i).toQ : ℝ) ≤ ((L1410Wq i).toQ : ℝ) := by
  intro i
  have h : (L1410Cq i).toQ - (L1410Lo i).toQ ≤ (L1410Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1410Hwhi : ∀ i, ((L1410Hi i).toQ : ℝ) - ((L1410Cq i).toQ : ℝ) ≤ ((L1410Wq i).toQ : ℝ) := by
  intro i
  have h : (L1410Hi i).toQ - (L1410Cq i).toQ ≤ (L1410Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1410Ctx : NLCtx L1410Cert :=
  mkCtx L1410Cert L1410Hlo L1410Hhi L1410Hwlo L1410Hwhi

/-- **The packed terminal accepts `L1410`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1410Term : pCheckTerm L1410W L1410Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1410TermPos : ∀ x ∈ L1410Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1410Ctx) L1410W_le L1410W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1410Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1410Shape pshapes_len)
    L1410Shape hpos hfoldPS L1410Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1410Bank {x : Fin 6 → ℝ} (hx : x ∈ L1410Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1410TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1411 -/

def L1411Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1411Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L1411Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(426073 : Int), 199999⟩]
def L1411Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1411Cert : NLICert6 := mkRad2Cert L1411Lo L1411Hi L1411Cq L1411Wq

def L1411W : Fin 6 → PInt := rad2W L1411Cert

theorem L1411W_le : ∀ i, (L1411Cert.wq i).toQ ≤ (L1411W i).toQ := rad2W_le _

theorem L1411W_nonneg : ∀ i, 0 ≤ (L1411Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1411Wq i).toQ := by fin_cases i <;> norm_num [L1411Wq, QR.toQ]
  exact h

theorem L1411Shape : L1411Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1411Hlo : ∀ i, ((L1411Lo i).toQ : ℝ) ≤ ((L1411Cq i).toQ : ℝ) := by
  intro i
  have h : (L1411Lo i).toQ ≤ (L1411Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1411Hhi : ∀ i, ((L1411Cq i).toQ : ℝ) ≤ ((L1411Hi i).toQ : ℝ) := by
  intro i
  have h : (L1411Cq i).toQ ≤ (L1411Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1411Hwlo : ∀ i, ((L1411Cq i).toQ : ℝ) - ((L1411Lo i).toQ : ℝ) ≤ ((L1411Wq i).toQ : ℝ) := by
  intro i
  have h : (L1411Cq i).toQ - (L1411Lo i).toQ ≤ (L1411Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1411Hwhi : ∀ i, ((L1411Hi i).toQ : ℝ) - ((L1411Cq i).toQ : ℝ) ≤ ((L1411Wq i).toQ : ℝ) := by
  intro i
  have h : (L1411Hi i).toQ - (L1411Cq i).toQ ≤ (L1411Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1411Ctx : NLCtx L1411Cert :=
  mkCtx L1411Cert L1411Hlo L1411Hhi L1411Hwlo L1411Hwhi

/-- **The packed terminal accepts `L1411`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1411Term : pCheckTerm L1411W L1411Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1411TermPos : ∀ x ∈ L1411Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1411Ctx) L1411W_le L1411W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1411Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1411Shape pshapes_len)
    L1411Shape hpos hfoldPS L1411Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1411Bank {x : Fin 6 → ℝ} (hx : x ∈ L1411Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1411TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1412 -/

def L1412Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(42897 : Int), 19999⟩]
def L1412Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1412Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(431867 : Int), 199999⟩]
def L1412Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1412Cert : NLICert6 := mkRad2Cert L1412Lo L1412Hi L1412Cq L1412Wq

def L1412W : Fin 6 → PInt := rad2W L1412Cert

theorem L1412W_le : ∀ i, (L1412Cert.wq i).toQ ≤ (L1412W i).toQ := rad2W_le _

theorem L1412W_nonneg : ∀ i, 0 ≤ (L1412Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1412Wq i).toQ := by fin_cases i <;> norm_num [L1412Wq, QR.toQ]
  exact h

theorem L1412Shape : L1412Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1412Hlo : ∀ i, ((L1412Lo i).toQ : ℝ) ≤ ((L1412Cq i).toQ : ℝ) := by
  intro i
  have h : (L1412Lo i).toQ ≤ (L1412Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1412Hhi : ∀ i, ((L1412Cq i).toQ : ℝ) ≤ ((L1412Hi i).toQ : ℝ) := by
  intro i
  have h : (L1412Cq i).toQ ≤ (L1412Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1412Hwlo : ∀ i, ((L1412Cq i).toQ : ℝ) - ((L1412Lo i).toQ : ℝ) ≤ ((L1412Wq i).toQ : ℝ) := by
  intro i
  have h : (L1412Cq i).toQ - (L1412Lo i).toQ ≤ (L1412Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1412Hwhi : ∀ i, ((L1412Hi i).toQ : ℝ) - ((L1412Cq i).toQ : ℝ) ≤ ((L1412Wq i).toQ : ℝ) := by
  intro i
  have h : (L1412Hi i).toQ - (L1412Cq i).toQ ≤ (L1412Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1412Ctx : NLCtx L1412Cert :=
  mkCtx L1412Cert L1412Hlo L1412Hhi L1412Hwlo L1412Hwhi

/-- **The packed terminal accepts `L1412`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1412Term : pCheckTerm L1412W L1412Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1412TermPos : ∀ x ∈ L1412Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1412Ctx) L1412W_le L1412W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1412Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1412Shape pshapes_len)
    L1412Shape hpos hfoldPS L1412Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1412Bank {x : Fin 6 → ℝ} (hx : x ∈ L1412Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1412TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1413 -/

def L1413Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1413Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L1413Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(426073 : Int), 199999⟩]
def L1413Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1413Cert : NLICert6 := mkRad2Cert L1413Lo L1413Hi L1413Cq L1413Wq

def L1413W : Fin 6 → PInt := rad2W L1413Cert

theorem L1413W_le : ∀ i, (L1413Cert.wq i).toQ ≤ (L1413W i).toQ := rad2W_le _

theorem L1413W_nonneg : ∀ i, 0 ≤ (L1413Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1413Wq i).toQ := by fin_cases i <;> norm_num [L1413Wq, QR.toQ]
  exact h

theorem L1413Shape : L1413Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1413Hlo : ∀ i, ((L1413Lo i).toQ : ℝ) ≤ ((L1413Cq i).toQ : ℝ) := by
  intro i
  have h : (L1413Lo i).toQ ≤ (L1413Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1413Hhi : ∀ i, ((L1413Cq i).toQ : ℝ) ≤ ((L1413Hi i).toQ : ℝ) := by
  intro i
  have h : (L1413Cq i).toQ ≤ (L1413Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1413Hwlo : ∀ i, ((L1413Cq i).toQ : ℝ) - ((L1413Lo i).toQ : ℝ) ≤ ((L1413Wq i).toQ : ℝ) := by
  intro i
  have h : (L1413Cq i).toQ - (L1413Lo i).toQ ≤ (L1413Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1413Hwhi : ∀ i, ((L1413Hi i).toQ : ℝ) - ((L1413Cq i).toQ : ℝ) ≤ ((L1413Wq i).toQ : ℝ) := by
  intro i
  have h : (L1413Hi i).toQ - (L1413Cq i).toQ ≤ (L1413Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1413Ctx : NLCtx L1413Cert :=
  mkCtx L1413Cert L1413Hlo L1413Hhi L1413Hwlo L1413Hwhi

/-- **The packed terminal accepts `L1413`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1413Term : pCheckTerm L1413W L1413Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1413TermPos : ∀ x ∈ L1413Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1413Ctx) L1413W_le L1413W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1413Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1413Shape pshapes_len)
    L1413Shape hpos hfoldPS L1413Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1413Bank {x : Fin 6 → ℝ} (hx : x ∈ L1413Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1413TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1414 -/

def L1414Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(42897 : Int), 19999⟩]
def L1414Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1414Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(431867 : Int), 199999⟩]
def L1414Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1414Cert : NLICert6 := mkRad2Cert L1414Lo L1414Hi L1414Cq L1414Wq

def L1414W : Fin 6 → PInt := rad2W L1414Cert

theorem L1414W_le : ∀ i, (L1414Cert.wq i).toQ ≤ (L1414W i).toQ := rad2W_le _

theorem L1414W_nonneg : ∀ i, 0 ≤ (L1414Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1414Wq i).toQ := by fin_cases i <;> norm_num [L1414Wq, QR.toQ]
  exact h

theorem L1414Shape : L1414Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1414Hlo : ∀ i, ((L1414Lo i).toQ : ℝ) ≤ ((L1414Cq i).toQ : ℝ) := by
  intro i
  have h : (L1414Lo i).toQ ≤ (L1414Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1414Hhi : ∀ i, ((L1414Cq i).toQ : ℝ) ≤ ((L1414Hi i).toQ : ℝ) := by
  intro i
  have h : (L1414Cq i).toQ ≤ (L1414Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1414Hwlo : ∀ i, ((L1414Cq i).toQ : ℝ) - ((L1414Lo i).toQ : ℝ) ≤ ((L1414Wq i).toQ : ℝ) := by
  intro i
  have h : (L1414Cq i).toQ - (L1414Lo i).toQ ≤ (L1414Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1414Hwhi : ∀ i, ((L1414Hi i).toQ : ℝ) - ((L1414Cq i).toQ : ℝ) ≤ ((L1414Wq i).toQ : ℝ) := by
  intro i
  have h : (L1414Hi i).toQ - (L1414Cq i).toQ ≤ (L1414Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1414Ctx : NLCtx L1414Cert :=
  mkCtx L1414Cert L1414Hlo L1414Hhi L1414Hwlo L1414Hwhi

/-- **The packed terminal accepts `L1414`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1414Term : pCheckTerm L1414W L1414Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1414TermPos : ∀ x ∈ L1414Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1414Ctx) L1414W_le L1414W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1414Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1414Shape pshapes_len)
    L1414Shape hpos hfoldPS L1414Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1414Bank {x : Fin 6 → ℝ} (hx : x ∈ L1414Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1414TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1415 -/

def L1415Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1415Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1415Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1415Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1415Cert : NLICert6 := mkRad2Cert L1415Lo L1415Hi L1415Cq L1415Wq

def L1415W : Fin 6 → PInt := rad2W L1415Cert

theorem L1415W_le : ∀ i, (L1415Cert.wq i).toQ ≤ (L1415W i).toQ := rad2W_le _

theorem L1415W_nonneg : ∀ i, 0 ≤ (L1415Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1415Wq i).toQ := by fin_cases i <;> norm_num [L1415Wq, QR.toQ]
  exact h

theorem L1415Shape : L1415Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1415Hlo : ∀ i, ((L1415Lo i).toQ : ℝ) ≤ ((L1415Cq i).toQ : ℝ) := by
  intro i
  have h : (L1415Lo i).toQ ≤ (L1415Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1415Hhi : ∀ i, ((L1415Cq i).toQ : ℝ) ≤ ((L1415Hi i).toQ : ℝ) := by
  intro i
  have h : (L1415Cq i).toQ ≤ (L1415Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1415Hwlo : ∀ i, ((L1415Cq i).toQ : ℝ) - ((L1415Lo i).toQ : ℝ) ≤ ((L1415Wq i).toQ : ℝ) := by
  intro i
  have h : (L1415Cq i).toQ - (L1415Lo i).toQ ≤ (L1415Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1415Hwhi : ∀ i, ((L1415Hi i).toQ : ℝ) - ((L1415Cq i).toQ : ℝ) ≤ ((L1415Wq i).toQ : ℝ) := by
  intro i
  have h : (L1415Hi i).toQ - (L1415Cq i).toQ ≤ (L1415Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1415Ctx : NLCtx L1415Cert :=
  mkCtx L1415Cert L1415Hlo L1415Hhi L1415Hwlo L1415Hwhi

/-- **The packed terminal accepts `L1415`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1415Term : pCheckTerm L1415W L1415Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1415TermPos : ∀ x ∈ L1415Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1415Ctx) L1415W_le L1415W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1415Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1415Shape pshapes_len)
    L1415Shape hpos hfoldPS L1415Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1415Bank {x : Fin 6 → ℝ} (hx : x ∈ L1415Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1415TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1416 -/

def L1416Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1416Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1416Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1416Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1416Cert : NLICert6 := mkRad2Cert L1416Lo L1416Hi L1416Cq L1416Wq

def L1416W : Fin 6 → PInt := rad2W L1416Cert

theorem L1416W_le : ∀ i, (L1416Cert.wq i).toQ ≤ (L1416W i).toQ := rad2W_le _

theorem L1416W_nonneg : ∀ i, 0 ≤ (L1416Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1416Wq i).toQ := by fin_cases i <;> norm_num [L1416Wq, QR.toQ]
  exact h

theorem L1416Shape : L1416Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1416Hlo : ∀ i, ((L1416Lo i).toQ : ℝ) ≤ ((L1416Cq i).toQ : ℝ) := by
  intro i
  have h : (L1416Lo i).toQ ≤ (L1416Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1416Hhi : ∀ i, ((L1416Cq i).toQ : ℝ) ≤ ((L1416Hi i).toQ : ℝ) := by
  intro i
  have h : (L1416Cq i).toQ ≤ (L1416Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1416Hwlo : ∀ i, ((L1416Cq i).toQ : ℝ) - ((L1416Lo i).toQ : ℝ) ≤ ((L1416Wq i).toQ : ℝ) := by
  intro i
  have h : (L1416Cq i).toQ - (L1416Lo i).toQ ≤ (L1416Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1416Hwhi : ∀ i, ((L1416Hi i).toQ : ℝ) - ((L1416Cq i).toQ : ℝ) ≤ ((L1416Wq i).toQ : ℝ) := by
  intro i
  have h : (L1416Hi i).toQ - (L1416Cq i).toQ ≤ (L1416Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1416Ctx : NLCtx L1416Cert :=
  mkCtx L1416Cert L1416Hlo L1416Hhi L1416Hwlo L1416Hwhi

/-- **The packed terminal accepts `L1416`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1416Term : pCheckTerm L1416W L1416Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1416TermPos : ∀ x ∈ L1416Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1416Ctx) L1416W_le L1416W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1416Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1416Shape pshapes_len)
    L1416Shape hpos hfoldPS L1416Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1416Bank {x : Fin 6 → ℝ} (hx : x ∈ L1416Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1416TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1417 -/

def L1417Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1417Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1417Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1417Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1417Cert : NLICert6 := mkRad2Cert L1417Lo L1417Hi L1417Cq L1417Wq

def L1417W : Fin 6 → PInt := rad2W L1417Cert

theorem L1417W_le : ∀ i, (L1417Cert.wq i).toQ ≤ (L1417W i).toQ := rad2W_le _

theorem L1417W_nonneg : ∀ i, 0 ≤ (L1417Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1417Wq i).toQ := by fin_cases i <;> norm_num [L1417Wq, QR.toQ]
  exact h

theorem L1417Shape : L1417Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1417Hlo : ∀ i, ((L1417Lo i).toQ : ℝ) ≤ ((L1417Cq i).toQ : ℝ) := by
  intro i
  have h : (L1417Lo i).toQ ≤ (L1417Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1417Hhi : ∀ i, ((L1417Cq i).toQ : ℝ) ≤ ((L1417Hi i).toQ : ℝ) := by
  intro i
  have h : (L1417Cq i).toQ ≤ (L1417Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1417Hwlo : ∀ i, ((L1417Cq i).toQ : ℝ) - ((L1417Lo i).toQ : ℝ) ≤ ((L1417Wq i).toQ : ℝ) := by
  intro i
  have h : (L1417Cq i).toQ - (L1417Lo i).toQ ≤ (L1417Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1417Hwhi : ∀ i, ((L1417Hi i).toQ : ℝ) - ((L1417Cq i).toQ : ℝ) ≤ ((L1417Wq i).toQ : ℝ) := by
  intro i
  have h : (L1417Hi i).toQ - (L1417Cq i).toQ ≤ (L1417Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1417Ctx : NLCtx L1417Cert :=
  mkCtx L1417Cert L1417Hlo L1417Hhi L1417Hwlo L1417Hwhi

/-- **The packed terminal accepts `L1417`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1417Term : pCheckTerm L1417W L1417Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1417TermPos : ∀ x ∈ L1417Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1417Ctx) L1417W_le L1417W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1417Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1417Shape pshapes_len)
    L1417Shape hpos hfoldPS L1417Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1417Bank {x : Fin 6 → ℝ} (hx : x ∈ L1417Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1417TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1418 -/

def L1418Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1418Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1418Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1418Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1418Cert : NLICert6 := mkRad2Cert L1418Lo L1418Hi L1418Cq L1418Wq

def L1418W : Fin 6 → PInt := rad2W L1418Cert

theorem L1418W_le : ∀ i, (L1418Cert.wq i).toQ ≤ (L1418W i).toQ := rad2W_le _

theorem L1418W_nonneg : ∀ i, 0 ≤ (L1418Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1418Wq i).toQ := by fin_cases i <;> norm_num [L1418Wq, QR.toQ]
  exact h

theorem L1418Shape : L1418Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1418Hlo : ∀ i, ((L1418Lo i).toQ : ℝ) ≤ ((L1418Cq i).toQ : ℝ) := by
  intro i
  have h : (L1418Lo i).toQ ≤ (L1418Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1418Hhi : ∀ i, ((L1418Cq i).toQ : ℝ) ≤ ((L1418Hi i).toQ : ℝ) := by
  intro i
  have h : (L1418Cq i).toQ ≤ (L1418Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1418Hwlo : ∀ i, ((L1418Cq i).toQ : ℝ) - ((L1418Lo i).toQ : ℝ) ≤ ((L1418Wq i).toQ : ℝ) := by
  intro i
  have h : (L1418Cq i).toQ - (L1418Lo i).toQ ≤ (L1418Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1418Hwhi : ∀ i, ((L1418Hi i).toQ : ℝ) - ((L1418Cq i).toQ : ℝ) ≤ ((L1418Wq i).toQ : ℝ) := by
  intro i
  have h : (L1418Hi i).toQ - (L1418Cq i).toQ ≤ (L1418Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1418Ctx : NLCtx L1418Cert :=
  mkCtx L1418Cert L1418Hlo L1418Hhi L1418Hwlo L1418Hwhi

/-- **The packed terminal accepts `L1418`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1418Term : pCheckTerm L1418W L1418Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1418TermPos : ∀ x ∈ L1418Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1418Ctx) L1418W_le L1418W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1418Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1418Shape pshapes_len)
    L1418Shape hpos hfoldPS L1418Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1418Bank {x : Fin 6 → ℝ} (hx : x ∈ L1418Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1418TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1419 -/

def L1419Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1419Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1419Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1419Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1419Cert : NLICert6 := mkRad2Cert L1419Lo L1419Hi L1419Cq L1419Wq

def L1419W : Fin 6 → PInt := rad2W L1419Cert

theorem L1419W_le : ∀ i, (L1419Cert.wq i).toQ ≤ (L1419W i).toQ := rad2W_le _

theorem L1419W_nonneg : ∀ i, 0 ≤ (L1419Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1419Wq i).toQ := by fin_cases i <;> norm_num [L1419Wq, QR.toQ]
  exact h

theorem L1419Shape : L1419Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1419Hlo : ∀ i, ((L1419Lo i).toQ : ℝ) ≤ ((L1419Cq i).toQ : ℝ) := by
  intro i
  have h : (L1419Lo i).toQ ≤ (L1419Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1419Hhi : ∀ i, ((L1419Cq i).toQ : ℝ) ≤ ((L1419Hi i).toQ : ℝ) := by
  intro i
  have h : (L1419Cq i).toQ ≤ (L1419Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1419Hwlo : ∀ i, ((L1419Cq i).toQ : ℝ) - ((L1419Lo i).toQ : ℝ) ≤ ((L1419Wq i).toQ : ℝ) := by
  intro i
  have h : (L1419Cq i).toQ - (L1419Lo i).toQ ≤ (L1419Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1419Hwhi : ∀ i, ((L1419Hi i).toQ : ℝ) - ((L1419Cq i).toQ : ℝ) ≤ ((L1419Wq i).toQ : ℝ) := by
  intro i
  have h : (L1419Hi i).toQ - (L1419Cq i).toQ ≤ (L1419Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1419Ctx : NLCtx L1419Cert :=
  mkCtx L1419Cert L1419Hlo L1419Hhi L1419Hwlo L1419Hwhi

/-- **The packed terminal accepts `L1419`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1419Term : pCheckTerm L1419W L1419Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1419TermPos : ∀ x ∈ L1419Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1419Ctx) L1419W_le L1419W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1419Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1419Shape pshapes_len)
    L1419Shape hpos hfoldPS L1419Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1419Bank {x : Fin 6 → ℝ} (hx : x ∈ L1419Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1419TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1420 -/

def L1420Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1420Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1420Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1420Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1420Cert : NLICert6 := mkRad2Cert L1420Lo L1420Hi L1420Cq L1420Wq

def L1420W : Fin 6 → PInt := rad2W L1420Cert

theorem L1420W_le : ∀ i, (L1420Cert.wq i).toQ ≤ (L1420W i).toQ := rad2W_le _

theorem L1420W_nonneg : ∀ i, 0 ≤ (L1420Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1420Wq i).toQ := by fin_cases i <;> norm_num [L1420Wq, QR.toQ]
  exact h

theorem L1420Shape : L1420Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1420Hlo : ∀ i, ((L1420Lo i).toQ : ℝ) ≤ ((L1420Cq i).toQ : ℝ) := by
  intro i
  have h : (L1420Lo i).toQ ≤ (L1420Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1420Hhi : ∀ i, ((L1420Cq i).toQ : ℝ) ≤ ((L1420Hi i).toQ : ℝ) := by
  intro i
  have h : (L1420Cq i).toQ ≤ (L1420Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1420Hwlo : ∀ i, ((L1420Cq i).toQ : ℝ) - ((L1420Lo i).toQ : ℝ) ≤ ((L1420Wq i).toQ : ℝ) := by
  intro i
  have h : (L1420Cq i).toQ - (L1420Lo i).toQ ≤ (L1420Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1420Hwhi : ∀ i, ((L1420Hi i).toQ : ℝ) - ((L1420Cq i).toQ : ℝ) ≤ ((L1420Wq i).toQ : ℝ) := by
  intro i
  have h : (L1420Hi i).toQ - (L1420Cq i).toQ ≤ (L1420Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1420Ctx : NLCtx L1420Cert :=
  mkCtx L1420Cert L1420Hlo L1420Hhi L1420Hwlo L1420Hwhi

/-- **The packed terminal accepts `L1420`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1420Term : pCheckTerm L1420W L1420Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1420TermPos : ∀ x ∈ L1420Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1420Ctx) L1420W_le L1420W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1420Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1420Shape pshapes_len)
    L1420Shape hpos hfoldPS L1420Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1420Bank {x : Fin 6 → ℝ} (hx : x ∈ L1420Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1420TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1421 -/

def L1421Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1421Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1421Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1421Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1421Cert : NLICert6 := mkRad2Cert L1421Lo L1421Hi L1421Cq L1421Wq

def L1421W : Fin 6 → PInt := rad2W L1421Cert

theorem L1421W_le : ∀ i, (L1421Cert.wq i).toQ ≤ (L1421W i).toQ := rad2W_le _

theorem L1421W_nonneg : ∀ i, 0 ≤ (L1421Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1421Wq i).toQ := by fin_cases i <;> norm_num [L1421Wq, QR.toQ]
  exact h

theorem L1421Shape : L1421Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1421Hlo : ∀ i, ((L1421Lo i).toQ : ℝ) ≤ ((L1421Cq i).toQ : ℝ) := by
  intro i
  have h : (L1421Lo i).toQ ≤ (L1421Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1421Hhi : ∀ i, ((L1421Cq i).toQ : ℝ) ≤ ((L1421Hi i).toQ : ℝ) := by
  intro i
  have h : (L1421Cq i).toQ ≤ (L1421Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1421Hwlo : ∀ i, ((L1421Cq i).toQ : ℝ) - ((L1421Lo i).toQ : ℝ) ≤ ((L1421Wq i).toQ : ℝ) := by
  intro i
  have h : (L1421Cq i).toQ - (L1421Lo i).toQ ≤ (L1421Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1421Hwhi : ∀ i, ((L1421Hi i).toQ : ℝ) - ((L1421Cq i).toQ : ℝ) ≤ ((L1421Wq i).toQ : ℝ) := by
  intro i
  have h : (L1421Hi i).toQ - (L1421Cq i).toQ ≤ (L1421Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1421Ctx : NLCtx L1421Cert :=
  mkCtx L1421Cert L1421Hlo L1421Hhi L1421Hwlo L1421Hwhi

/-- **The packed terminal accepts `L1421`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1421Term : pCheckTerm L1421W L1421Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1421TermPos : ∀ x ∈ L1421Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1421Ctx) L1421W_le L1421W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1421Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1421Shape pshapes_len)
    L1421Shape hpos hfoldPS L1421Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1421Bank {x : Fin 6 → ℝ} (hx : x ∈ L1421Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1421TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1422 -/

def L1422Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1422Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1422Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1422Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1422Cert : NLICert6 := mkRad2Cert L1422Lo L1422Hi L1422Cq L1422Wq

def L1422W : Fin 6 → PInt := rad2W L1422Cert

theorem L1422W_le : ∀ i, (L1422Cert.wq i).toQ ≤ (L1422W i).toQ := rad2W_le _

theorem L1422W_nonneg : ∀ i, 0 ≤ (L1422Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1422Wq i).toQ := by fin_cases i <;> norm_num [L1422Wq, QR.toQ]
  exact h

theorem L1422Shape : L1422Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1422Hlo : ∀ i, ((L1422Lo i).toQ : ℝ) ≤ ((L1422Cq i).toQ : ℝ) := by
  intro i
  have h : (L1422Lo i).toQ ≤ (L1422Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1422Hhi : ∀ i, ((L1422Cq i).toQ : ℝ) ≤ ((L1422Hi i).toQ : ℝ) := by
  intro i
  have h : (L1422Cq i).toQ ≤ (L1422Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1422Hwlo : ∀ i, ((L1422Cq i).toQ : ℝ) - ((L1422Lo i).toQ : ℝ) ≤ ((L1422Wq i).toQ : ℝ) := by
  intro i
  have h : (L1422Cq i).toQ - (L1422Lo i).toQ ≤ (L1422Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1422Hwhi : ∀ i, ((L1422Hi i).toQ : ℝ) - ((L1422Cq i).toQ : ℝ) ≤ ((L1422Wq i).toQ : ℝ) := by
  intro i
  have h : (L1422Hi i).toQ - (L1422Cq i).toQ ≤ (L1422Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1422Ctx : NLCtx L1422Cert :=
  mkCtx L1422Cert L1422Hlo L1422Hhi L1422Hwlo L1422Hwhi

/-- **The packed terminal accepts `L1422`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1422Term : pCheckTerm L1422W L1422Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1422TermPos : ∀ x ∈ L1422Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1422Ctx) L1422W_le L1422W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1422Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1422Shape pshapes_len)
    L1422Shape hpos hfoldPS L1422Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1422Bank {x : Fin 6 → ℝ} (hx : x ∈ L1422Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1422TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1423 -/

def L1423Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1423Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1423Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1423Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1423Cert : NLICert6 := mkRad2Cert L1423Lo L1423Hi L1423Cq L1423Wq

def L1423W : Fin 6 → PInt := rad2W L1423Cert

theorem L1423W_le : ∀ i, (L1423Cert.wq i).toQ ≤ (L1423W i).toQ := rad2W_le _

theorem L1423W_nonneg : ∀ i, 0 ≤ (L1423Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1423Wq i).toQ := by fin_cases i <;> norm_num [L1423Wq, QR.toQ]
  exact h

theorem L1423Shape : L1423Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1423Hlo : ∀ i, ((L1423Lo i).toQ : ℝ) ≤ ((L1423Cq i).toQ : ℝ) := by
  intro i
  have h : (L1423Lo i).toQ ≤ (L1423Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1423Hhi : ∀ i, ((L1423Cq i).toQ : ℝ) ≤ ((L1423Hi i).toQ : ℝ) := by
  intro i
  have h : (L1423Cq i).toQ ≤ (L1423Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1423Hwlo : ∀ i, ((L1423Cq i).toQ : ℝ) - ((L1423Lo i).toQ : ℝ) ≤ ((L1423Wq i).toQ : ℝ) := by
  intro i
  have h : (L1423Cq i).toQ - (L1423Lo i).toQ ≤ (L1423Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1423Hwhi : ∀ i, ((L1423Hi i).toQ : ℝ) - ((L1423Cq i).toQ : ℝ) ≤ ((L1423Wq i).toQ : ℝ) := by
  intro i
  have h : (L1423Hi i).toQ - (L1423Cq i).toQ ≤ (L1423Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1423Ctx : NLCtx L1423Cert :=
  mkCtx L1423Cert L1423Hlo L1423Hhi L1423Hwlo L1423Hwhi

/-- **The packed terminal accepts `L1423`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1423Term : pCheckTerm L1423W L1423Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1423TermPos : ∀ x ∈ L1423Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1423Ctx) L1423W_le L1423W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1423Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1423Shape pshapes_len)
    L1423Shape hpos hfoldPS L1423Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1423Bank {x : Fin 6 → ℝ} (hx : x ∈ L1423Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1423TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
