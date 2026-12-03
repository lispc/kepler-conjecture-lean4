/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_028 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0448 -/

def L0448Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0448Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0448Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0448Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0448Cert : NLICert6 := mkRad2Cert L0448Lo L0448Hi L0448Cq L0448Wq

def L0448W : Fin 6 → PInt := rad2W L0448Cert

theorem L0448W_le : ∀ i, (L0448Cert.wq i).toQ ≤ (L0448W i).toQ := rad2W_le _

theorem L0448W_nonneg : ∀ i, 0 ≤ (L0448Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0448Wq i).toQ := by fin_cases i <;> norm_num [L0448Wq, QR.toQ]
  exact h

theorem L0448Shape : L0448Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0448Hlo : ∀ i, ((L0448Lo i).toQ : ℝ) ≤ ((L0448Cq i).toQ : ℝ) := by
  intro i
  have h : (L0448Lo i).toQ ≤ (L0448Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0448Hhi : ∀ i, ((L0448Cq i).toQ : ℝ) ≤ ((L0448Hi i).toQ : ℝ) := by
  intro i
  have h : (L0448Cq i).toQ ≤ (L0448Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0448Hwlo : ∀ i, ((L0448Cq i).toQ : ℝ) - ((L0448Lo i).toQ : ℝ) ≤ ((L0448Wq i).toQ : ℝ) := by
  intro i
  have h : (L0448Cq i).toQ - (L0448Lo i).toQ ≤ (L0448Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0448Hwhi : ∀ i, ((L0448Hi i).toQ : ℝ) - ((L0448Cq i).toQ : ℝ) ≤ ((L0448Wq i).toQ : ℝ) := by
  intro i
  have h : (L0448Hi i).toQ - (L0448Cq i).toQ ≤ (L0448Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0448Ctx : NLCtx L0448Cert :=
  mkCtx L0448Cert L0448Hlo L0448Hhi L0448Hwlo L0448Hwhi

/-- **The packed terminal accepts `L0448`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0448Term : pCheckTerm L0448W L0448Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0448TermPos : ∀ x ∈ L0448Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0448Ctx) L0448W_le L0448W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0448Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0448Shape pshapes_len)
    L0448Shape hpos hfoldPS L0448Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0448Bank {x : Fin 6 → ℝ} (hx : x ∈ L0448Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0448TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0449 -/

def L0449Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0449Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0449Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0449Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0449Cert : NLICert6 := mkRad2Cert L0449Lo L0449Hi L0449Cq L0449Wq

def L0449W : Fin 6 → PInt := rad2W L0449Cert

theorem L0449W_le : ∀ i, (L0449Cert.wq i).toQ ≤ (L0449W i).toQ := rad2W_le _

theorem L0449W_nonneg : ∀ i, 0 ≤ (L0449Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0449Wq i).toQ := by fin_cases i <;> norm_num [L0449Wq, QR.toQ]
  exact h

theorem L0449Shape : L0449Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0449Hlo : ∀ i, ((L0449Lo i).toQ : ℝ) ≤ ((L0449Cq i).toQ : ℝ) := by
  intro i
  have h : (L0449Lo i).toQ ≤ (L0449Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0449Hhi : ∀ i, ((L0449Cq i).toQ : ℝ) ≤ ((L0449Hi i).toQ : ℝ) := by
  intro i
  have h : (L0449Cq i).toQ ≤ (L0449Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0449Hwlo : ∀ i, ((L0449Cq i).toQ : ℝ) - ((L0449Lo i).toQ : ℝ) ≤ ((L0449Wq i).toQ : ℝ) := by
  intro i
  have h : (L0449Cq i).toQ - (L0449Lo i).toQ ≤ (L0449Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0449Hwhi : ∀ i, ((L0449Hi i).toQ : ℝ) - ((L0449Cq i).toQ : ℝ) ≤ ((L0449Wq i).toQ : ℝ) := by
  intro i
  have h : (L0449Hi i).toQ - (L0449Cq i).toQ ≤ (L0449Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0449Ctx : NLCtx L0449Cert :=
  mkCtx L0449Cert L0449Hlo L0449Hhi L0449Hwlo L0449Hwhi

/-- **The packed terminal accepts `L0449`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0449Term : pCheckTerm L0449W L0449Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0449TermPos : ∀ x ∈ L0449Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0449Ctx) L0449W_le L0449W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0449Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0449Shape pshapes_len)
    L0449Shape hpos hfoldPS L0449Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0449Bank {x : Fin 6 → ℝ} (hx : x ∈ L0449Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0449TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0450 -/

def L0450Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0450Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0450Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0450Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0450Cert : NLICert6 := mkRad2Cert L0450Lo L0450Hi L0450Cq L0450Wq

def L0450W : Fin 6 → PInt := rad2W L0450Cert

theorem L0450W_le : ∀ i, (L0450Cert.wq i).toQ ≤ (L0450W i).toQ := rad2W_le _

theorem L0450W_nonneg : ∀ i, 0 ≤ (L0450Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0450Wq i).toQ := by fin_cases i <;> norm_num [L0450Wq, QR.toQ]
  exact h

theorem L0450Shape : L0450Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0450Hlo : ∀ i, ((L0450Lo i).toQ : ℝ) ≤ ((L0450Cq i).toQ : ℝ) := by
  intro i
  have h : (L0450Lo i).toQ ≤ (L0450Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0450Hhi : ∀ i, ((L0450Cq i).toQ : ℝ) ≤ ((L0450Hi i).toQ : ℝ) := by
  intro i
  have h : (L0450Cq i).toQ ≤ (L0450Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0450Hwlo : ∀ i, ((L0450Cq i).toQ : ℝ) - ((L0450Lo i).toQ : ℝ) ≤ ((L0450Wq i).toQ : ℝ) := by
  intro i
  have h : (L0450Cq i).toQ - (L0450Lo i).toQ ≤ (L0450Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0450Hwhi : ∀ i, ((L0450Hi i).toQ : ℝ) - ((L0450Cq i).toQ : ℝ) ≤ ((L0450Wq i).toQ : ℝ) := by
  intro i
  have h : (L0450Hi i).toQ - (L0450Cq i).toQ ≤ (L0450Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0450Ctx : NLCtx L0450Cert :=
  mkCtx L0450Cert L0450Hlo L0450Hhi L0450Hwlo L0450Hwhi

/-- **The packed terminal accepts `L0450`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0450Term : pCheckTerm L0450W L0450Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0450TermPos : ∀ x ∈ L0450Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0450Ctx) L0450W_le L0450W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0450Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0450Shape pshapes_len)
    L0450Shape hpos hfoldPS L0450Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0450Bank {x : Fin 6 → ℝ} (hx : x ∈ L0450Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0450TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0451 -/

def L0451Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0451Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0451Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0451Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0451Cert : NLICert6 := mkRad2Cert L0451Lo L0451Hi L0451Cq L0451Wq

def L0451W : Fin 6 → PInt := rad2W L0451Cert

theorem L0451W_le : ∀ i, (L0451Cert.wq i).toQ ≤ (L0451W i).toQ := rad2W_le _

theorem L0451W_nonneg : ∀ i, 0 ≤ (L0451Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0451Wq i).toQ := by fin_cases i <;> norm_num [L0451Wq, QR.toQ]
  exact h

theorem L0451Shape : L0451Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0451Hlo : ∀ i, ((L0451Lo i).toQ : ℝ) ≤ ((L0451Cq i).toQ : ℝ) := by
  intro i
  have h : (L0451Lo i).toQ ≤ (L0451Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0451Hhi : ∀ i, ((L0451Cq i).toQ : ℝ) ≤ ((L0451Hi i).toQ : ℝ) := by
  intro i
  have h : (L0451Cq i).toQ ≤ (L0451Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0451Hwlo : ∀ i, ((L0451Cq i).toQ : ℝ) - ((L0451Lo i).toQ : ℝ) ≤ ((L0451Wq i).toQ : ℝ) := by
  intro i
  have h : (L0451Cq i).toQ - (L0451Lo i).toQ ≤ (L0451Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0451Hwhi : ∀ i, ((L0451Hi i).toQ : ℝ) - ((L0451Cq i).toQ : ℝ) ≤ ((L0451Wq i).toQ : ℝ) := by
  intro i
  have h : (L0451Hi i).toQ - (L0451Cq i).toQ ≤ (L0451Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0451Ctx : NLCtx L0451Cert :=
  mkCtx L0451Cert L0451Hlo L0451Hhi L0451Hwlo L0451Hwhi

/-- **The packed terminal accepts `L0451`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0451Term : pCheckTerm L0451W L0451Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0451TermPos : ∀ x ∈ L0451Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0451Ctx) L0451W_le L0451W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0451Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0451Shape pshapes_len)
    L0451Shape hpos hfoldPS L0451Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0451Bank {x : Fin 6 → ℝ} (hx : x ∈ L0451Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0451TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0452 -/

def L0452Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0452Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0452Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0452Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0452Cert : NLICert6 := mkRad2Cert L0452Lo L0452Hi L0452Cq L0452Wq

def L0452W : Fin 6 → PInt := rad2W L0452Cert

theorem L0452W_le : ∀ i, (L0452Cert.wq i).toQ ≤ (L0452W i).toQ := rad2W_le _

theorem L0452W_nonneg : ∀ i, 0 ≤ (L0452Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0452Wq i).toQ := by fin_cases i <;> norm_num [L0452Wq, QR.toQ]
  exact h

theorem L0452Shape : L0452Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0452Hlo : ∀ i, ((L0452Lo i).toQ : ℝ) ≤ ((L0452Cq i).toQ : ℝ) := by
  intro i
  have h : (L0452Lo i).toQ ≤ (L0452Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0452Hhi : ∀ i, ((L0452Cq i).toQ : ℝ) ≤ ((L0452Hi i).toQ : ℝ) := by
  intro i
  have h : (L0452Cq i).toQ ≤ (L0452Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0452Hwlo : ∀ i, ((L0452Cq i).toQ : ℝ) - ((L0452Lo i).toQ : ℝ) ≤ ((L0452Wq i).toQ : ℝ) := by
  intro i
  have h : (L0452Cq i).toQ - (L0452Lo i).toQ ≤ (L0452Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0452Hwhi : ∀ i, ((L0452Hi i).toQ : ℝ) - ((L0452Cq i).toQ : ℝ) ≤ ((L0452Wq i).toQ : ℝ) := by
  intro i
  have h : (L0452Hi i).toQ - (L0452Cq i).toQ ≤ (L0452Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0452Ctx : NLCtx L0452Cert :=
  mkCtx L0452Cert L0452Hlo L0452Hhi L0452Hwlo L0452Hwhi

/-- **The packed terminal accepts `L0452`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0452Term : pCheckTerm L0452W L0452Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0452TermPos : ∀ x ∈ L0452Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0452Ctx) L0452W_le L0452W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0452Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0452Shape pshapes_len)
    L0452Shape hpos hfoldPS L0452Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0452Bank {x : Fin 6 → ℝ} (hx : x ∈ L0452Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0452TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0453 -/

def L0453Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0453Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0453Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0453Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0453Cert : NLICert6 := mkRad2Cert L0453Lo L0453Hi L0453Cq L0453Wq

def L0453W : Fin 6 → PInt := rad2W L0453Cert

theorem L0453W_le : ∀ i, (L0453Cert.wq i).toQ ≤ (L0453W i).toQ := rad2W_le _

theorem L0453W_nonneg : ∀ i, 0 ≤ (L0453Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0453Wq i).toQ := by fin_cases i <;> norm_num [L0453Wq, QR.toQ]
  exact h

theorem L0453Shape : L0453Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0453Hlo : ∀ i, ((L0453Lo i).toQ : ℝ) ≤ ((L0453Cq i).toQ : ℝ) := by
  intro i
  have h : (L0453Lo i).toQ ≤ (L0453Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0453Hhi : ∀ i, ((L0453Cq i).toQ : ℝ) ≤ ((L0453Hi i).toQ : ℝ) := by
  intro i
  have h : (L0453Cq i).toQ ≤ (L0453Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0453Hwlo : ∀ i, ((L0453Cq i).toQ : ℝ) - ((L0453Lo i).toQ : ℝ) ≤ ((L0453Wq i).toQ : ℝ) := by
  intro i
  have h : (L0453Cq i).toQ - (L0453Lo i).toQ ≤ (L0453Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0453Hwhi : ∀ i, ((L0453Hi i).toQ : ℝ) - ((L0453Cq i).toQ : ℝ) ≤ ((L0453Wq i).toQ : ℝ) := by
  intro i
  have h : (L0453Hi i).toQ - (L0453Cq i).toQ ≤ (L0453Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0453Ctx : NLCtx L0453Cert :=
  mkCtx L0453Cert L0453Hlo L0453Hhi L0453Hwlo L0453Hwhi

/-- **The packed terminal accepts `L0453`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0453Term : pCheckTerm L0453W L0453Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0453TermPos : ∀ x ∈ L0453Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0453Ctx) L0453W_le L0453W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0453Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0453Shape pshapes_len)
    L0453Shape hpos hfoldPS L0453Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0453Bank {x : Fin 6 → ℝ} (hx : x ∈ L0453Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0453TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0454 -/

def L0454Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0454Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0454Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0454Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0454Cert : NLICert6 := mkRad2Cert L0454Lo L0454Hi L0454Cq L0454Wq

def L0454W : Fin 6 → PInt := rad2W L0454Cert

theorem L0454W_le : ∀ i, (L0454Cert.wq i).toQ ≤ (L0454W i).toQ := rad2W_le _

theorem L0454W_nonneg : ∀ i, 0 ≤ (L0454Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0454Wq i).toQ := by fin_cases i <;> norm_num [L0454Wq, QR.toQ]
  exact h

theorem L0454Shape : L0454Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0454Hlo : ∀ i, ((L0454Lo i).toQ : ℝ) ≤ ((L0454Cq i).toQ : ℝ) := by
  intro i
  have h : (L0454Lo i).toQ ≤ (L0454Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0454Hhi : ∀ i, ((L0454Cq i).toQ : ℝ) ≤ ((L0454Hi i).toQ : ℝ) := by
  intro i
  have h : (L0454Cq i).toQ ≤ (L0454Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0454Hwlo : ∀ i, ((L0454Cq i).toQ : ℝ) - ((L0454Lo i).toQ : ℝ) ≤ ((L0454Wq i).toQ : ℝ) := by
  intro i
  have h : (L0454Cq i).toQ - (L0454Lo i).toQ ≤ (L0454Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0454Hwhi : ∀ i, ((L0454Hi i).toQ : ℝ) - ((L0454Cq i).toQ : ℝ) ≤ ((L0454Wq i).toQ : ℝ) := by
  intro i
  have h : (L0454Hi i).toQ - (L0454Cq i).toQ ≤ (L0454Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0454Ctx : NLCtx L0454Cert :=
  mkCtx L0454Cert L0454Hlo L0454Hhi L0454Hwlo L0454Hwhi

/-- **The packed terminal accepts `L0454`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0454Term : pCheckTerm L0454W L0454Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0454TermPos : ∀ x ∈ L0454Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0454Ctx) L0454W_le L0454W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0454Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0454Shape pshapes_len)
    L0454Shape hpos hfoldPS L0454Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0454Bank {x : Fin 6 → ℝ} (hx : x ∈ L0454Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0454TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0455 -/

def L0455Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0455Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0455Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0455Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0455Cert : NLICert6 := mkRad2Cert L0455Lo L0455Hi L0455Cq L0455Wq

def L0455W : Fin 6 → PInt := rad2W L0455Cert

theorem L0455W_le : ∀ i, (L0455Cert.wq i).toQ ≤ (L0455W i).toQ := rad2W_le _

theorem L0455W_nonneg : ∀ i, 0 ≤ (L0455Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0455Wq i).toQ := by fin_cases i <;> norm_num [L0455Wq, QR.toQ]
  exact h

theorem L0455Shape : L0455Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0455Hlo : ∀ i, ((L0455Lo i).toQ : ℝ) ≤ ((L0455Cq i).toQ : ℝ) := by
  intro i
  have h : (L0455Lo i).toQ ≤ (L0455Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0455Hhi : ∀ i, ((L0455Cq i).toQ : ℝ) ≤ ((L0455Hi i).toQ : ℝ) := by
  intro i
  have h : (L0455Cq i).toQ ≤ (L0455Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0455Hwlo : ∀ i, ((L0455Cq i).toQ : ℝ) - ((L0455Lo i).toQ : ℝ) ≤ ((L0455Wq i).toQ : ℝ) := by
  intro i
  have h : (L0455Cq i).toQ - (L0455Lo i).toQ ≤ (L0455Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0455Hwhi : ∀ i, ((L0455Hi i).toQ : ℝ) - ((L0455Cq i).toQ : ℝ) ≤ ((L0455Wq i).toQ : ℝ) := by
  intro i
  have h : (L0455Hi i).toQ - (L0455Cq i).toQ ≤ (L0455Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0455Ctx : NLCtx L0455Cert :=
  mkCtx L0455Cert L0455Hlo L0455Hhi L0455Hwlo L0455Hwhi

/-- **The packed terminal accepts `L0455`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0455Term : pCheckTerm L0455W L0455Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0455TermPos : ∀ x ∈ L0455Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0455Ctx) L0455W_le L0455W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0455Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0455Shape pshapes_len)
    L0455Shape hpos hfoldPS L0455Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0455Bank {x : Fin 6 → ℝ} (hx : x ∈ L0455Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0455TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0456 -/

def L0456Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0456Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0456Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0456Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0456Cert : NLICert6 := mkRad2Cert L0456Lo L0456Hi L0456Cq L0456Wq

def L0456W : Fin 6 → PInt := rad2W L0456Cert

theorem L0456W_le : ∀ i, (L0456Cert.wq i).toQ ≤ (L0456W i).toQ := rad2W_le _

theorem L0456W_nonneg : ∀ i, 0 ≤ (L0456Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0456Wq i).toQ := by fin_cases i <;> norm_num [L0456Wq, QR.toQ]
  exact h

theorem L0456Shape : L0456Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0456Hlo : ∀ i, ((L0456Lo i).toQ : ℝ) ≤ ((L0456Cq i).toQ : ℝ) := by
  intro i
  have h : (L0456Lo i).toQ ≤ (L0456Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0456Hhi : ∀ i, ((L0456Cq i).toQ : ℝ) ≤ ((L0456Hi i).toQ : ℝ) := by
  intro i
  have h : (L0456Cq i).toQ ≤ (L0456Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0456Hwlo : ∀ i, ((L0456Cq i).toQ : ℝ) - ((L0456Lo i).toQ : ℝ) ≤ ((L0456Wq i).toQ : ℝ) := by
  intro i
  have h : (L0456Cq i).toQ - (L0456Lo i).toQ ≤ (L0456Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0456Hwhi : ∀ i, ((L0456Hi i).toQ : ℝ) - ((L0456Cq i).toQ : ℝ) ≤ ((L0456Wq i).toQ : ℝ) := by
  intro i
  have h : (L0456Hi i).toQ - (L0456Cq i).toQ ≤ (L0456Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0456Ctx : NLCtx L0456Cert :=
  mkCtx L0456Cert L0456Hlo L0456Hhi L0456Hwlo L0456Hwhi

/-- **The packed terminal accepts `L0456`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0456Term : pCheckTerm L0456W L0456Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0456TermPos : ∀ x ∈ L0456Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0456Ctx) L0456W_le L0456W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0456Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0456Shape pshapes_len)
    L0456Shape hpos hfoldPS L0456Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0456Bank {x : Fin 6 → ℝ} (hx : x ∈ L0456Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0456TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0457 -/

def L0457Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0457Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0457Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0457Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0457Cert : NLICert6 := mkRad2Cert L0457Lo L0457Hi L0457Cq L0457Wq

def L0457W : Fin 6 → PInt := rad2W L0457Cert

theorem L0457W_le : ∀ i, (L0457Cert.wq i).toQ ≤ (L0457W i).toQ := rad2W_le _

theorem L0457W_nonneg : ∀ i, 0 ≤ (L0457Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0457Wq i).toQ := by fin_cases i <;> norm_num [L0457Wq, QR.toQ]
  exact h

theorem L0457Shape : L0457Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0457Hlo : ∀ i, ((L0457Lo i).toQ : ℝ) ≤ ((L0457Cq i).toQ : ℝ) := by
  intro i
  have h : (L0457Lo i).toQ ≤ (L0457Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0457Hhi : ∀ i, ((L0457Cq i).toQ : ℝ) ≤ ((L0457Hi i).toQ : ℝ) := by
  intro i
  have h : (L0457Cq i).toQ ≤ (L0457Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0457Hwlo : ∀ i, ((L0457Cq i).toQ : ℝ) - ((L0457Lo i).toQ : ℝ) ≤ ((L0457Wq i).toQ : ℝ) := by
  intro i
  have h : (L0457Cq i).toQ - (L0457Lo i).toQ ≤ (L0457Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0457Hwhi : ∀ i, ((L0457Hi i).toQ : ℝ) - ((L0457Cq i).toQ : ℝ) ≤ ((L0457Wq i).toQ : ℝ) := by
  intro i
  have h : (L0457Hi i).toQ - (L0457Cq i).toQ ≤ (L0457Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0457Ctx : NLCtx L0457Cert :=
  mkCtx L0457Cert L0457Hlo L0457Hhi L0457Hwlo L0457Hwhi

/-- **The packed terminal accepts `L0457`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0457Term : pCheckTerm L0457W L0457Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0457TermPos : ∀ x ∈ L0457Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0457Ctx) L0457W_le L0457W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0457Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0457Shape pshapes_len)
    L0457Shape hpos hfoldPS L0457Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0457Bank {x : Fin 6 → ℝ} (hx : x ∈ L0457Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0457TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0458 -/

def L0458Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0458Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0458Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0458Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0458Cert : NLICert6 := mkRad2Cert L0458Lo L0458Hi L0458Cq L0458Wq

def L0458W : Fin 6 → PInt := rad2W L0458Cert

theorem L0458W_le : ∀ i, (L0458Cert.wq i).toQ ≤ (L0458W i).toQ := rad2W_le _

theorem L0458W_nonneg : ∀ i, 0 ≤ (L0458Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0458Wq i).toQ := by fin_cases i <;> norm_num [L0458Wq, QR.toQ]
  exact h

theorem L0458Shape : L0458Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0458Hlo : ∀ i, ((L0458Lo i).toQ : ℝ) ≤ ((L0458Cq i).toQ : ℝ) := by
  intro i
  have h : (L0458Lo i).toQ ≤ (L0458Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0458Hhi : ∀ i, ((L0458Cq i).toQ : ℝ) ≤ ((L0458Hi i).toQ : ℝ) := by
  intro i
  have h : (L0458Cq i).toQ ≤ (L0458Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0458Hwlo : ∀ i, ((L0458Cq i).toQ : ℝ) - ((L0458Lo i).toQ : ℝ) ≤ ((L0458Wq i).toQ : ℝ) := by
  intro i
  have h : (L0458Cq i).toQ - (L0458Lo i).toQ ≤ (L0458Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0458Hwhi : ∀ i, ((L0458Hi i).toQ : ℝ) - ((L0458Cq i).toQ : ℝ) ≤ ((L0458Wq i).toQ : ℝ) := by
  intro i
  have h : (L0458Hi i).toQ - (L0458Cq i).toQ ≤ (L0458Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0458Ctx : NLCtx L0458Cert :=
  mkCtx L0458Cert L0458Hlo L0458Hhi L0458Hwlo L0458Hwhi

/-- **The packed terminal accepts `L0458`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0458Term : pCheckTerm L0458W L0458Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0458TermPos : ∀ x ∈ L0458Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0458Ctx) L0458W_le L0458W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0458Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0458Shape pshapes_len)
    L0458Shape hpos hfoldPS L0458Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0458Bank {x : Fin 6 → ℝ} (hx : x ∈ L0458Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0458TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0459 -/

def L0459Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0459Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0459Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0459Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0459Cert : NLICert6 := mkRad2Cert L0459Lo L0459Hi L0459Cq L0459Wq

def L0459W : Fin 6 → PInt := rad2W L0459Cert

theorem L0459W_le : ∀ i, (L0459Cert.wq i).toQ ≤ (L0459W i).toQ := rad2W_le _

theorem L0459W_nonneg : ∀ i, 0 ≤ (L0459Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0459Wq i).toQ := by fin_cases i <;> norm_num [L0459Wq, QR.toQ]
  exact h

theorem L0459Shape : L0459Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0459Hlo : ∀ i, ((L0459Lo i).toQ : ℝ) ≤ ((L0459Cq i).toQ : ℝ) := by
  intro i
  have h : (L0459Lo i).toQ ≤ (L0459Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0459Hhi : ∀ i, ((L0459Cq i).toQ : ℝ) ≤ ((L0459Hi i).toQ : ℝ) := by
  intro i
  have h : (L0459Cq i).toQ ≤ (L0459Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0459Hwlo : ∀ i, ((L0459Cq i).toQ : ℝ) - ((L0459Lo i).toQ : ℝ) ≤ ((L0459Wq i).toQ : ℝ) := by
  intro i
  have h : (L0459Cq i).toQ - (L0459Lo i).toQ ≤ (L0459Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0459Hwhi : ∀ i, ((L0459Hi i).toQ : ℝ) - ((L0459Cq i).toQ : ℝ) ≤ ((L0459Wq i).toQ : ℝ) := by
  intro i
  have h : (L0459Hi i).toQ - (L0459Cq i).toQ ≤ (L0459Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0459Ctx : NLCtx L0459Cert :=
  mkCtx L0459Cert L0459Hlo L0459Hhi L0459Hwlo L0459Hwhi

/-- **The packed terminal accepts `L0459`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0459Term : pCheckTerm L0459W L0459Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0459TermPos : ∀ x ∈ L0459Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0459Ctx) L0459W_le L0459W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0459Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0459Shape pshapes_len)
    L0459Shape hpos hfoldPS L0459Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0459Bank {x : Fin 6 → ℝ} (hx : x ∈ L0459Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0459TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0460 -/

def L0460Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0460Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0460Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0460Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0460Cert : NLICert6 := mkRad2Cert L0460Lo L0460Hi L0460Cq L0460Wq

def L0460W : Fin 6 → PInt := rad2W L0460Cert

theorem L0460W_le : ∀ i, (L0460Cert.wq i).toQ ≤ (L0460W i).toQ := rad2W_le _

theorem L0460W_nonneg : ∀ i, 0 ≤ (L0460Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0460Wq i).toQ := by fin_cases i <;> norm_num [L0460Wq, QR.toQ]
  exact h

theorem L0460Shape : L0460Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0460Hlo : ∀ i, ((L0460Lo i).toQ : ℝ) ≤ ((L0460Cq i).toQ : ℝ) := by
  intro i
  have h : (L0460Lo i).toQ ≤ (L0460Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0460Hhi : ∀ i, ((L0460Cq i).toQ : ℝ) ≤ ((L0460Hi i).toQ : ℝ) := by
  intro i
  have h : (L0460Cq i).toQ ≤ (L0460Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0460Hwlo : ∀ i, ((L0460Cq i).toQ : ℝ) - ((L0460Lo i).toQ : ℝ) ≤ ((L0460Wq i).toQ : ℝ) := by
  intro i
  have h : (L0460Cq i).toQ - (L0460Lo i).toQ ≤ (L0460Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0460Hwhi : ∀ i, ((L0460Hi i).toQ : ℝ) - ((L0460Cq i).toQ : ℝ) ≤ ((L0460Wq i).toQ : ℝ) := by
  intro i
  have h : (L0460Hi i).toQ - (L0460Cq i).toQ ≤ (L0460Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0460Ctx : NLCtx L0460Cert :=
  mkCtx L0460Cert L0460Hlo L0460Hhi L0460Hwlo L0460Hwhi

/-- **The packed terminal accepts `L0460`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0460Term : pCheckTerm L0460W L0460Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0460TermPos : ∀ x ∈ L0460Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0460Ctx) L0460W_le L0460W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0460Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0460Shape pshapes_len)
    L0460Shape hpos hfoldPS L0460Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0460Bank {x : Fin 6 → ℝ} (hx : x ∈ L0460Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0460TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0461 -/

def L0461Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0461Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0461Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0461Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0461Cert : NLICert6 := mkRad2Cert L0461Lo L0461Hi L0461Cq L0461Wq

def L0461W : Fin 6 → PInt := rad2W L0461Cert

theorem L0461W_le : ∀ i, (L0461Cert.wq i).toQ ≤ (L0461W i).toQ := rad2W_le _

theorem L0461W_nonneg : ∀ i, 0 ≤ (L0461Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0461Wq i).toQ := by fin_cases i <;> norm_num [L0461Wq, QR.toQ]
  exact h

theorem L0461Shape : L0461Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0461Hlo : ∀ i, ((L0461Lo i).toQ : ℝ) ≤ ((L0461Cq i).toQ : ℝ) := by
  intro i
  have h : (L0461Lo i).toQ ≤ (L0461Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0461Hhi : ∀ i, ((L0461Cq i).toQ : ℝ) ≤ ((L0461Hi i).toQ : ℝ) := by
  intro i
  have h : (L0461Cq i).toQ ≤ (L0461Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0461Hwlo : ∀ i, ((L0461Cq i).toQ : ℝ) - ((L0461Lo i).toQ : ℝ) ≤ ((L0461Wq i).toQ : ℝ) := by
  intro i
  have h : (L0461Cq i).toQ - (L0461Lo i).toQ ≤ (L0461Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0461Hwhi : ∀ i, ((L0461Hi i).toQ : ℝ) - ((L0461Cq i).toQ : ℝ) ≤ ((L0461Wq i).toQ : ℝ) := by
  intro i
  have h : (L0461Hi i).toQ - (L0461Cq i).toQ ≤ (L0461Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0461Ctx : NLCtx L0461Cert :=
  mkCtx L0461Cert L0461Hlo L0461Hhi L0461Hwlo L0461Hwhi

/-- **The packed terminal accepts `L0461`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0461Term : pCheckTerm L0461W L0461Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0461TermPos : ∀ x ∈ L0461Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0461Ctx) L0461W_le L0461W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0461Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0461Shape pshapes_len)
    L0461Shape hpos hfoldPS L0461Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0461Bank {x : Fin 6 → ℝ} (hx : x ∈ L0461Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0461TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0462 -/

def L0462Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0462Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0462Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0462Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0462Cert : NLICert6 := mkRad2Cert L0462Lo L0462Hi L0462Cq L0462Wq

def L0462W : Fin 6 → PInt := rad2W L0462Cert

theorem L0462W_le : ∀ i, (L0462Cert.wq i).toQ ≤ (L0462W i).toQ := rad2W_le _

theorem L0462W_nonneg : ∀ i, 0 ≤ (L0462Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0462Wq i).toQ := by fin_cases i <;> norm_num [L0462Wq, QR.toQ]
  exact h

theorem L0462Shape : L0462Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0462Hlo : ∀ i, ((L0462Lo i).toQ : ℝ) ≤ ((L0462Cq i).toQ : ℝ) := by
  intro i
  have h : (L0462Lo i).toQ ≤ (L0462Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0462Hhi : ∀ i, ((L0462Cq i).toQ : ℝ) ≤ ((L0462Hi i).toQ : ℝ) := by
  intro i
  have h : (L0462Cq i).toQ ≤ (L0462Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0462Hwlo : ∀ i, ((L0462Cq i).toQ : ℝ) - ((L0462Lo i).toQ : ℝ) ≤ ((L0462Wq i).toQ : ℝ) := by
  intro i
  have h : (L0462Cq i).toQ - (L0462Lo i).toQ ≤ (L0462Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0462Hwhi : ∀ i, ((L0462Hi i).toQ : ℝ) - ((L0462Cq i).toQ : ℝ) ≤ ((L0462Wq i).toQ : ℝ) := by
  intro i
  have h : (L0462Hi i).toQ - (L0462Cq i).toQ ≤ (L0462Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0462Ctx : NLCtx L0462Cert :=
  mkCtx L0462Cert L0462Hlo L0462Hhi L0462Hwlo L0462Hwhi

/-- **The packed terminal accepts `L0462`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0462Term : pCheckTerm L0462W L0462Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0462TermPos : ∀ x ∈ L0462Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0462Ctx) L0462W_le L0462W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0462Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0462Shape pshapes_len)
    L0462Shape hpos hfoldPS L0462Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0462Bank {x : Fin 6 → ℝ} (hx : x ∈ L0462Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0462TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0463 -/

def L0463Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0463Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0463Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0463Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0463Cert : NLICert6 := mkRad2Cert L0463Lo L0463Hi L0463Cq L0463Wq

def L0463W : Fin 6 → PInt := rad2W L0463Cert

theorem L0463W_le : ∀ i, (L0463Cert.wq i).toQ ≤ (L0463W i).toQ := rad2W_le _

theorem L0463W_nonneg : ∀ i, 0 ≤ (L0463Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0463Wq i).toQ := by fin_cases i <;> norm_num [L0463Wq, QR.toQ]
  exact h

theorem L0463Shape : L0463Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0463Hlo : ∀ i, ((L0463Lo i).toQ : ℝ) ≤ ((L0463Cq i).toQ : ℝ) := by
  intro i
  have h : (L0463Lo i).toQ ≤ (L0463Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0463Hhi : ∀ i, ((L0463Cq i).toQ : ℝ) ≤ ((L0463Hi i).toQ : ℝ) := by
  intro i
  have h : (L0463Cq i).toQ ≤ (L0463Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0463Hwlo : ∀ i, ((L0463Cq i).toQ : ℝ) - ((L0463Lo i).toQ : ℝ) ≤ ((L0463Wq i).toQ : ℝ) := by
  intro i
  have h : (L0463Cq i).toQ - (L0463Lo i).toQ ≤ (L0463Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0463Hwhi : ∀ i, ((L0463Hi i).toQ : ℝ) - ((L0463Cq i).toQ : ℝ) ≤ ((L0463Wq i).toQ : ℝ) := by
  intro i
  have h : (L0463Hi i).toQ - (L0463Cq i).toQ ≤ (L0463Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0463Ctx : NLCtx L0463Cert :=
  mkCtx L0463Cert L0463Hlo L0463Hhi L0463Hwlo L0463Hwhi

/-- **The packed terminal accepts `L0463`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0463Term : pCheckTerm L0463W L0463Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0463TermPos : ∀ x ∈ L0463Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0463Ctx) L0463W_le L0463W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0463Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0463Shape pshapes_len)
    L0463Shape hpos hfoldPS L0463Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0463Bank {x : Fin 6 → ℝ} (hx : x ∈ L0463Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0463TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
