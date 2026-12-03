/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_081 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1296 -/

def L1296Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1296Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1296Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1296Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1296Cert : NLICert6 := mkRad2Cert L1296Lo L1296Hi L1296Cq L1296Wq

def L1296W : Fin 6 → PInt := rad2W L1296Cert

theorem L1296W_le : ∀ i, (L1296Cert.wq i).toQ ≤ (L1296W i).toQ := rad2W_le _

theorem L1296W_nonneg : ∀ i, 0 ≤ (L1296Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1296Wq i).toQ := by fin_cases i <;> norm_num [L1296Wq, QR.toQ]
  exact h

theorem L1296Shape : L1296Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1296Hlo : ∀ i, ((L1296Lo i).toQ : ℝ) ≤ ((L1296Cq i).toQ : ℝ) := by
  intro i
  have h : (L1296Lo i).toQ ≤ (L1296Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1296Hhi : ∀ i, ((L1296Cq i).toQ : ℝ) ≤ ((L1296Hi i).toQ : ℝ) := by
  intro i
  have h : (L1296Cq i).toQ ≤ (L1296Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1296Hwlo : ∀ i, ((L1296Cq i).toQ : ℝ) - ((L1296Lo i).toQ : ℝ) ≤ ((L1296Wq i).toQ : ℝ) := by
  intro i
  have h : (L1296Cq i).toQ - (L1296Lo i).toQ ≤ (L1296Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1296Hwhi : ∀ i, ((L1296Hi i).toQ : ℝ) - ((L1296Cq i).toQ : ℝ) ≤ ((L1296Wq i).toQ : ℝ) := by
  intro i
  have h : (L1296Hi i).toQ - (L1296Cq i).toQ ≤ (L1296Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1296Ctx : NLCtx L1296Cert :=
  mkCtx L1296Cert L1296Hlo L1296Hhi L1296Hwlo L1296Hwhi

/-- **The packed terminal accepts `L1296`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1296Term : pCheckTerm L1296W L1296Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1296TermPos : ∀ x ∈ L1296Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1296Ctx) L1296W_le L1296W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1296Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1296Shape pshapes_len)
    L1296Shape hpos hfoldPS L1296Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1296Bank {x : Fin 6 → ℝ} (hx : x ∈ L1296Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1296TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1297 -/

def L1297Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1297Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1297Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1297Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1297Cert : NLICert6 := mkRad2Cert L1297Lo L1297Hi L1297Cq L1297Wq

def L1297W : Fin 6 → PInt := rad2W L1297Cert

theorem L1297W_le : ∀ i, (L1297Cert.wq i).toQ ≤ (L1297W i).toQ := rad2W_le _

theorem L1297W_nonneg : ∀ i, 0 ≤ (L1297Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1297Wq i).toQ := by fin_cases i <;> norm_num [L1297Wq, QR.toQ]
  exact h

theorem L1297Shape : L1297Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1297Hlo : ∀ i, ((L1297Lo i).toQ : ℝ) ≤ ((L1297Cq i).toQ : ℝ) := by
  intro i
  have h : (L1297Lo i).toQ ≤ (L1297Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1297Hhi : ∀ i, ((L1297Cq i).toQ : ℝ) ≤ ((L1297Hi i).toQ : ℝ) := by
  intro i
  have h : (L1297Cq i).toQ ≤ (L1297Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1297Hwlo : ∀ i, ((L1297Cq i).toQ : ℝ) - ((L1297Lo i).toQ : ℝ) ≤ ((L1297Wq i).toQ : ℝ) := by
  intro i
  have h : (L1297Cq i).toQ - (L1297Lo i).toQ ≤ (L1297Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1297Hwhi : ∀ i, ((L1297Hi i).toQ : ℝ) - ((L1297Cq i).toQ : ℝ) ≤ ((L1297Wq i).toQ : ℝ) := by
  intro i
  have h : (L1297Hi i).toQ - (L1297Cq i).toQ ≤ (L1297Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1297Ctx : NLCtx L1297Cert :=
  mkCtx L1297Cert L1297Hlo L1297Hhi L1297Hwlo L1297Hwhi

/-- **The packed terminal accepts `L1297`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1297Term : pCheckTerm L1297W L1297Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1297TermPos : ∀ x ∈ L1297Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1297Ctx) L1297W_le L1297W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1297Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1297Shape pshapes_len)
    L1297Shape hpos hfoldPS L1297Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1297Bank {x : Fin 6 → ℝ} (hx : x ∈ L1297Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1297TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1298 -/

def L1298Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1298Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1298Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1298Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1298Cert : NLICert6 := mkRad2Cert L1298Lo L1298Hi L1298Cq L1298Wq

def L1298W : Fin 6 → PInt := rad2W L1298Cert

theorem L1298W_le : ∀ i, (L1298Cert.wq i).toQ ≤ (L1298W i).toQ := rad2W_le _

theorem L1298W_nonneg : ∀ i, 0 ≤ (L1298Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1298Wq i).toQ := by fin_cases i <;> norm_num [L1298Wq, QR.toQ]
  exact h

theorem L1298Shape : L1298Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1298Hlo : ∀ i, ((L1298Lo i).toQ : ℝ) ≤ ((L1298Cq i).toQ : ℝ) := by
  intro i
  have h : (L1298Lo i).toQ ≤ (L1298Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1298Hhi : ∀ i, ((L1298Cq i).toQ : ℝ) ≤ ((L1298Hi i).toQ : ℝ) := by
  intro i
  have h : (L1298Cq i).toQ ≤ (L1298Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1298Hwlo : ∀ i, ((L1298Cq i).toQ : ℝ) - ((L1298Lo i).toQ : ℝ) ≤ ((L1298Wq i).toQ : ℝ) := by
  intro i
  have h : (L1298Cq i).toQ - (L1298Lo i).toQ ≤ (L1298Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1298Hwhi : ∀ i, ((L1298Hi i).toQ : ℝ) - ((L1298Cq i).toQ : ℝ) ≤ ((L1298Wq i).toQ : ℝ) := by
  intro i
  have h : (L1298Hi i).toQ - (L1298Cq i).toQ ≤ (L1298Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1298Ctx : NLCtx L1298Cert :=
  mkCtx L1298Cert L1298Hlo L1298Hhi L1298Hwlo L1298Hwhi

/-- **The packed terminal accepts `L1298`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1298Term : pCheckTerm L1298W L1298Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1298TermPos : ∀ x ∈ L1298Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1298Ctx) L1298W_le L1298W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1298Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1298Shape pshapes_len)
    L1298Shape hpos hfoldPS L1298Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1298Bank {x : Fin 6 → ℝ} (hx : x ∈ L1298Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1298TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1299 -/

def L1299Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1299Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1299Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1299Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1299Cert : NLICert6 := mkRad2Cert L1299Lo L1299Hi L1299Cq L1299Wq

def L1299W : Fin 6 → PInt := rad2W L1299Cert

theorem L1299W_le : ∀ i, (L1299Cert.wq i).toQ ≤ (L1299W i).toQ := rad2W_le _

theorem L1299W_nonneg : ∀ i, 0 ≤ (L1299Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1299Wq i).toQ := by fin_cases i <;> norm_num [L1299Wq, QR.toQ]
  exact h

theorem L1299Shape : L1299Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1299Hlo : ∀ i, ((L1299Lo i).toQ : ℝ) ≤ ((L1299Cq i).toQ : ℝ) := by
  intro i
  have h : (L1299Lo i).toQ ≤ (L1299Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1299Hhi : ∀ i, ((L1299Cq i).toQ : ℝ) ≤ ((L1299Hi i).toQ : ℝ) := by
  intro i
  have h : (L1299Cq i).toQ ≤ (L1299Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1299Hwlo : ∀ i, ((L1299Cq i).toQ : ℝ) - ((L1299Lo i).toQ : ℝ) ≤ ((L1299Wq i).toQ : ℝ) := by
  intro i
  have h : (L1299Cq i).toQ - (L1299Lo i).toQ ≤ (L1299Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1299Hwhi : ∀ i, ((L1299Hi i).toQ : ℝ) - ((L1299Cq i).toQ : ℝ) ≤ ((L1299Wq i).toQ : ℝ) := by
  intro i
  have h : (L1299Hi i).toQ - (L1299Cq i).toQ ≤ (L1299Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1299Ctx : NLCtx L1299Cert :=
  mkCtx L1299Cert L1299Hlo L1299Hhi L1299Hwlo L1299Hwhi

/-- **The packed terminal accepts `L1299`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1299Term : pCheckTerm L1299W L1299Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1299TermPos : ∀ x ∈ L1299Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1299Ctx) L1299W_le L1299W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1299Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1299Shape pshapes_len)
    L1299Shape hpos hfoldPS L1299Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1299Bank {x : Fin 6 → ℝ} (hx : x ∈ L1299Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1299TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1300 -/

def L1300Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1300Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1300Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1300Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1300Cert : NLICert6 := mkRad2Cert L1300Lo L1300Hi L1300Cq L1300Wq

def L1300W : Fin 6 → PInt := rad2W L1300Cert

theorem L1300W_le : ∀ i, (L1300Cert.wq i).toQ ≤ (L1300W i).toQ := rad2W_le _

theorem L1300W_nonneg : ∀ i, 0 ≤ (L1300Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1300Wq i).toQ := by fin_cases i <;> norm_num [L1300Wq, QR.toQ]
  exact h

theorem L1300Shape : L1300Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1300Hlo : ∀ i, ((L1300Lo i).toQ : ℝ) ≤ ((L1300Cq i).toQ : ℝ) := by
  intro i
  have h : (L1300Lo i).toQ ≤ (L1300Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1300Hhi : ∀ i, ((L1300Cq i).toQ : ℝ) ≤ ((L1300Hi i).toQ : ℝ) := by
  intro i
  have h : (L1300Cq i).toQ ≤ (L1300Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1300Hwlo : ∀ i, ((L1300Cq i).toQ : ℝ) - ((L1300Lo i).toQ : ℝ) ≤ ((L1300Wq i).toQ : ℝ) := by
  intro i
  have h : (L1300Cq i).toQ - (L1300Lo i).toQ ≤ (L1300Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1300Hwhi : ∀ i, ((L1300Hi i).toQ : ℝ) - ((L1300Cq i).toQ : ℝ) ≤ ((L1300Wq i).toQ : ℝ) := by
  intro i
  have h : (L1300Hi i).toQ - (L1300Cq i).toQ ≤ (L1300Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1300Ctx : NLCtx L1300Cert :=
  mkCtx L1300Cert L1300Hlo L1300Hhi L1300Hwlo L1300Hwhi

/-- **The packed terminal accepts `L1300`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1300Term : pCheckTerm L1300W L1300Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1300TermPos : ∀ x ∈ L1300Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1300Ctx) L1300W_le L1300W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1300Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1300Shape pshapes_len)
    L1300Shape hpos hfoldPS L1300Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1300Bank {x : Fin 6 → ℝ} (hx : x ∈ L1300Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1300TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1301 -/

def L1301Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1301Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1301Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1301Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1301Cert : NLICert6 := mkRad2Cert L1301Lo L1301Hi L1301Cq L1301Wq

def L1301W : Fin 6 → PInt := rad2W L1301Cert

theorem L1301W_le : ∀ i, (L1301Cert.wq i).toQ ≤ (L1301W i).toQ := rad2W_le _

theorem L1301W_nonneg : ∀ i, 0 ≤ (L1301Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1301Wq i).toQ := by fin_cases i <;> norm_num [L1301Wq, QR.toQ]
  exact h

theorem L1301Shape : L1301Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1301Hlo : ∀ i, ((L1301Lo i).toQ : ℝ) ≤ ((L1301Cq i).toQ : ℝ) := by
  intro i
  have h : (L1301Lo i).toQ ≤ (L1301Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1301Hhi : ∀ i, ((L1301Cq i).toQ : ℝ) ≤ ((L1301Hi i).toQ : ℝ) := by
  intro i
  have h : (L1301Cq i).toQ ≤ (L1301Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1301Hwlo : ∀ i, ((L1301Cq i).toQ : ℝ) - ((L1301Lo i).toQ : ℝ) ≤ ((L1301Wq i).toQ : ℝ) := by
  intro i
  have h : (L1301Cq i).toQ - (L1301Lo i).toQ ≤ (L1301Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1301Hwhi : ∀ i, ((L1301Hi i).toQ : ℝ) - ((L1301Cq i).toQ : ℝ) ≤ ((L1301Wq i).toQ : ℝ) := by
  intro i
  have h : (L1301Hi i).toQ - (L1301Cq i).toQ ≤ (L1301Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1301Ctx : NLCtx L1301Cert :=
  mkCtx L1301Cert L1301Hlo L1301Hhi L1301Hwlo L1301Hwhi

/-- **The packed terminal accepts `L1301`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1301Term : pCheckTerm L1301W L1301Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1301TermPos : ∀ x ∈ L1301Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1301Ctx) L1301W_le L1301W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1301Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1301Shape pshapes_len)
    L1301Shape hpos hfoldPS L1301Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1301Bank {x : Fin 6 → ℝ} (hx : x ∈ L1301Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1301TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1302 -/

def L1302Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1302Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1302Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1302Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1302Cert : NLICert6 := mkRad2Cert L1302Lo L1302Hi L1302Cq L1302Wq

def L1302W : Fin 6 → PInt := rad2W L1302Cert

theorem L1302W_le : ∀ i, (L1302Cert.wq i).toQ ≤ (L1302W i).toQ := rad2W_le _

theorem L1302W_nonneg : ∀ i, 0 ≤ (L1302Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1302Wq i).toQ := by fin_cases i <;> norm_num [L1302Wq, QR.toQ]
  exact h

theorem L1302Shape : L1302Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1302Hlo : ∀ i, ((L1302Lo i).toQ : ℝ) ≤ ((L1302Cq i).toQ : ℝ) := by
  intro i
  have h : (L1302Lo i).toQ ≤ (L1302Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1302Hhi : ∀ i, ((L1302Cq i).toQ : ℝ) ≤ ((L1302Hi i).toQ : ℝ) := by
  intro i
  have h : (L1302Cq i).toQ ≤ (L1302Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1302Hwlo : ∀ i, ((L1302Cq i).toQ : ℝ) - ((L1302Lo i).toQ : ℝ) ≤ ((L1302Wq i).toQ : ℝ) := by
  intro i
  have h : (L1302Cq i).toQ - (L1302Lo i).toQ ≤ (L1302Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1302Hwhi : ∀ i, ((L1302Hi i).toQ : ℝ) - ((L1302Cq i).toQ : ℝ) ≤ ((L1302Wq i).toQ : ℝ) := by
  intro i
  have h : (L1302Hi i).toQ - (L1302Cq i).toQ ≤ (L1302Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1302Ctx : NLCtx L1302Cert :=
  mkCtx L1302Cert L1302Hlo L1302Hhi L1302Hwlo L1302Hwhi

/-- **The packed terminal accepts `L1302`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1302Term : pCheckTerm L1302W L1302Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1302TermPos : ∀ x ∈ L1302Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1302Ctx) L1302W_le L1302W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1302Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1302Shape pshapes_len)
    L1302Shape hpos hfoldPS L1302Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1302Bank {x : Fin 6 → ℝ} (hx : x ∈ L1302Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1302TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1303 -/

def L1303Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1303Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1303Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1303Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1303Cert : NLICert6 := mkRad2Cert L1303Lo L1303Hi L1303Cq L1303Wq

def L1303W : Fin 6 → PInt := rad2W L1303Cert

theorem L1303W_le : ∀ i, (L1303Cert.wq i).toQ ≤ (L1303W i).toQ := rad2W_le _

theorem L1303W_nonneg : ∀ i, 0 ≤ (L1303Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1303Wq i).toQ := by fin_cases i <;> norm_num [L1303Wq, QR.toQ]
  exact h

theorem L1303Shape : L1303Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1303Hlo : ∀ i, ((L1303Lo i).toQ : ℝ) ≤ ((L1303Cq i).toQ : ℝ) := by
  intro i
  have h : (L1303Lo i).toQ ≤ (L1303Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1303Hhi : ∀ i, ((L1303Cq i).toQ : ℝ) ≤ ((L1303Hi i).toQ : ℝ) := by
  intro i
  have h : (L1303Cq i).toQ ≤ (L1303Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1303Hwlo : ∀ i, ((L1303Cq i).toQ : ℝ) - ((L1303Lo i).toQ : ℝ) ≤ ((L1303Wq i).toQ : ℝ) := by
  intro i
  have h : (L1303Cq i).toQ - (L1303Lo i).toQ ≤ (L1303Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1303Hwhi : ∀ i, ((L1303Hi i).toQ : ℝ) - ((L1303Cq i).toQ : ℝ) ≤ ((L1303Wq i).toQ : ℝ) := by
  intro i
  have h : (L1303Hi i).toQ - (L1303Cq i).toQ ≤ (L1303Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1303Ctx : NLCtx L1303Cert :=
  mkCtx L1303Cert L1303Hlo L1303Hhi L1303Hwlo L1303Hwhi

/-- **The packed terminal accepts `L1303`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1303Term : pCheckTerm L1303W L1303Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1303TermPos : ∀ x ∈ L1303Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1303Ctx) L1303W_le L1303W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1303Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1303Shape pshapes_len)
    L1303Shape hpos hfoldPS L1303Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1303Bank {x : Fin 6 → ℝ} (hx : x ∈ L1303Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1303TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1304 -/

def L1304Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1304Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1304Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1304Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1304Cert : NLICert6 := mkRad2Cert L1304Lo L1304Hi L1304Cq L1304Wq

def L1304W : Fin 6 → PInt := rad2W L1304Cert

theorem L1304W_le : ∀ i, (L1304Cert.wq i).toQ ≤ (L1304W i).toQ := rad2W_le _

theorem L1304W_nonneg : ∀ i, 0 ≤ (L1304Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1304Wq i).toQ := by fin_cases i <;> norm_num [L1304Wq, QR.toQ]
  exact h

theorem L1304Shape : L1304Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1304Hlo : ∀ i, ((L1304Lo i).toQ : ℝ) ≤ ((L1304Cq i).toQ : ℝ) := by
  intro i
  have h : (L1304Lo i).toQ ≤ (L1304Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1304Hhi : ∀ i, ((L1304Cq i).toQ : ℝ) ≤ ((L1304Hi i).toQ : ℝ) := by
  intro i
  have h : (L1304Cq i).toQ ≤ (L1304Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1304Hwlo : ∀ i, ((L1304Cq i).toQ : ℝ) - ((L1304Lo i).toQ : ℝ) ≤ ((L1304Wq i).toQ : ℝ) := by
  intro i
  have h : (L1304Cq i).toQ - (L1304Lo i).toQ ≤ (L1304Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1304Hwhi : ∀ i, ((L1304Hi i).toQ : ℝ) - ((L1304Cq i).toQ : ℝ) ≤ ((L1304Wq i).toQ : ℝ) := by
  intro i
  have h : (L1304Hi i).toQ - (L1304Cq i).toQ ≤ (L1304Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1304Ctx : NLCtx L1304Cert :=
  mkCtx L1304Cert L1304Hlo L1304Hhi L1304Hwlo L1304Hwhi

/-- **The packed terminal accepts `L1304`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1304Term : pCheckTerm L1304W L1304Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1304TermPos : ∀ x ∈ L1304Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1304Ctx) L1304W_le L1304W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1304Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1304Shape pshapes_len)
    L1304Shape hpos hfoldPS L1304Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1304Bank {x : Fin 6 → ℝ} (hx : x ∈ L1304Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1304TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1305 -/

def L1305Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1305Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1305Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1305Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1305Cert : NLICert6 := mkRad2Cert L1305Lo L1305Hi L1305Cq L1305Wq

def L1305W : Fin 6 → PInt := rad2W L1305Cert

theorem L1305W_le : ∀ i, (L1305Cert.wq i).toQ ≤ (L1305W i).toQ := rad2W_le _

theorem L1305W_nonneg : ∀ i, 0 ≤ (L1305Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1305Wq i).toQ := by fin_cases i <;> norm_num [L1305Wq, QR.toQ]
  exact h

theorem L1305Shape : L1305Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1305Hlo : ∀ i, ((L1305Lo i).toQ : ℝ) ≤ ((L1305Cq i).toQ : ℝ) := by
  intro i
  have h : (L1305Lo i).toQ ≤ (L1305Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1305Hhi : ∀ i, ((L1305Cq i).toQ : ℝ) ≤ ((L1305Hi i).toQ : ℝ) := by
  intro i
  have h : (L1305Cq i).toQ ≤ (L1305Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1305Hwlo : ∀ i, ((L1305Cq i).toQ : ℝ) - ((L1305Lo i).toQ : ℝ) ≤ ((L1305Wq i).toQ : ℝ) := by
  intro i
  have h : (L1305Cq i).toQ - (L1305Lo i).toQ ≤ (L1305Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1305Hwhi : ∀ i, ((L1305Hi i).toQ : ℝ) - ((L1305Cq i).toQ : ℝ) ≤ ((L1305Wq i).toQ : ℝ) := by
  intro i
  have h : (L1305Hi i).toQ - (L1305Cq i).toQ ≤ (L1305Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1305Ctx : NLCtx L1305Cert :=
  mkCtx L1305Cert L1305Hlo L1305Hhi L1305Hwlo L1305Hwhi

/-- **The packed terminal accepts `L1305`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1305Term : pCheckTerm L1305W L1305Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1305TermPos : ∀ x ∈ L1305Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1305Ctx) L1305W_le L1305W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1305Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1305Shape pshapes_len)
    L1305Shape hpos hfoldPS L1305Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1305Bank {x : Fin 6 → ℝ} (hx : x ∈ L1305Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1305TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1306 -/

def L1306Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1306Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1306Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1306Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1306Cert : NLICert6 := mkRad2Cert L1306Lo L1306Hi L1306Cq L1306Wq

def L1306W : Fin 6 → PInt := rad2W L1306Cert

theorem L1306W_le : ∀ i, (L1306Cert.wq i).toQ ≤ (L1306W i).toQ := rad2W_le _

theorem L1306W_nonneg : ∀ i, 0 ≤ (L1306Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1306Wq i).toQ := by fin_cases i <;> norm_num [L1306Wq, QR.toQ]
  exact h

theorem L1306Shape : L1306Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1306Hlo : ∀ i, ((L1306Lo i).toQ : ℝ) ≤ ((L1306Cq i).toQ : ℝ) := by
  intro i
  have h : (L1306Lo i).toQ ≤ (L1306Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1306Hhi : ∀ i, ((L1306Cq i).toQ : ℝ) ≤ ((L1306Hi i).toQ : ℝ) := by
  intro i
  have h : (L1306Cq i).toQ ≤ (L1306Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1306Hwlo : ∀ i, ((L1306Cq i).toQ : ℝ) - ((L1306Lo i).toQ : ℝ) ≤ ((L1306Wq i).toQ : ℝ) := by
  intro i
  have h : (L1306Cq i).toQ - (L1306Lo i).toQ ≤ (L1306Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1306Hwhi : ∀ i, ((L1306Hi i).toQ : ℝ) - ((L1306Cq i).toQ : ℝ) ≤ ((L1306Wq i).toQ : ℝ) := by
  intro i
  have h : (L1306Hi i).toQ - (L1306Cq i).toQ ≤ (L1306Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1306Ctx : NLCtx L1306Cert :=
  mkCtx L1306Cert L1306Hlo L1306Hhi L1306Hwlo L1306Hwhi

/-- **The packed terminal accepts `L1306`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1306Term : pCheckTerm L1306W L1306Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1306TermPos : ∀ x ∈ L1306Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1306Ctx) L1306W_le L1306W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1306Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1306Shape pshapes_len)
    L1306Shape hpos hfoldPS L1306Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1306Bank {x : Fin 6 → ℝ} (hx : x ∈ L1306Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1306TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1307 -/

def L1307Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1307Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1307Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1307Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1307Cert : NLICert6 := mkRad2Cert L1307Lo L1307Hi L1307Cq L1307Wq

def L1307W : Fin 6 → PInt := rad2W L1307Cert

theorem L1307W_le : ∀ i, (L1307Cert.wq i).toQ ≤ (L1307W i).toQ := rad2W_le _

theorem L1307W_nonneg : ∀ i, 0 ≤ (L1307Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1307Wq i).toQ := by fin_cases i <;> norm_num [L1307Wq, QR.toQ]
  exact h

theorem L1307Shape : L1307Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1307Hlo : ∀ i, ((L1307Lo i).toQ : ℝ) ≤ ((L1307Cq i).toQ : ℝ) := by
  intro i
  have h : (L1307Lo i).toQ ≤ (L1307Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1307Hhi : ∀ i, ((L1307Cq i).toQ : ℝ) ≤ ((L1307Hi i).toQ : ℝ) := by
  intro i
  have h : (L1307Cq i).toQ ≤ (L1307Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1307Hwlo : ∀ i, ((L1307Cq i).toQ : ℝ) - ((L1307Lo i).toQ : ℝ) ≤ ((L1307Wq i).toQ : ℝ) := by
  intro i
  have h : (L1307Cq i).toQ - (L1307Lo i).toQ ≤ (L1307Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1307Hwhi : ∀ i, ((L1307Hi i).toQ : ℝ) - ((L1307Cq i).toQ : ℝ) ≤ ((L1307Wq i).toQ : ℝ) := by
  intro i
  have h : (L1307Hi i).toQ - (L1307Cq i).toQ ≤ (L1307Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1307Ctx : NLCtx L1307Cert :=
  mkCtx L1307Cert L1307Hlo L1307Hhi L1307Hwlo L1307Hwhi

/-- **The packed terminal accepts `L1307`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1307Term : pCheckTerm L1307W L1307Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1307TermPos : ∀ x ∈ L1307Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1307Ctx) L1307W_le L1307W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1307Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1307Shape pshapes_len)
    L1307Shape hpos hfoldPS L1307Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1307Bank {x : Fin 6 → ℝ} (hx : x ∈ L1307Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1307TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1308 -/

def L1308Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1308Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1308Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1308Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1308Cert : NLICert6 := mkRad2Cert L1308Lo L1308Hi L1308Cq L1308Wq

def L1308W : Fin 6 → PInt := rad2W L1308Cert

theorem L1308W_le : ∀ i, (L1308Cert.wq i).toQ ≤ (L1308W i).toQ := rad2W_le _

theorem L1308W_nonneg : ∀ i, 0 ≤ (L1308Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1308Wq i).toQ := by fin_cases i <;> norm_num [L1308Wq, QR.toQ]
  exact h

theorem L1308Shape : L1308Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1308Hlo : ∀ i, ((L1308Lo i).toQ : ℝ) ≤ ((L1308Cq i).toQ : ℝ) := by
  intro i
  have h : (L1308Lo i).toQ ≤ (L1308Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1308Hhi : ∀ i, ((L1308Cq i).toQ : ℝ) ≤ ((L1308Hi i).toQ : ℝ) := by
  intro i
  have h : (L1308Cq i).toQ ≤ (L1308Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1308Hwlo : ∀ i, ((L1308Cq i).toQ : ℝ) - ((L1308Lo i).toQ : ℝ) ≤ ((L1308Wq i).toQ : ℝ) := by
  intro i
  have h : (L1308Cq i).toQ - (L1308Lo i).toQ ≤ (L1308Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1308Hwhi : ∀ i, ((L1308Hi i).toQ : ℝ) - ((L1308Cq i).toQ : ℝ) ≤ ((L1308Wq i).toQ : ℝ) := by
  intro i
  have h : (L1308Hi i).toQ - (L1308Cq i).toQ ≤ (L1308Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1308Ctx : NLCtx L1308Cert :=
  mkCtx L1308Cert L1308Hlo L1308Hhi L1308Hwlo L1308Hwhi

/-- **The packed terminal accepts `L1308`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1308Term : pCheckTerm L1308W L1308Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1308TermPos : ∀ x ∈ L1308Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1308Ctx) L1308W_le L1308W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1308Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1308Shape pshapes_len)
    L1308Shape hpos hfoldPS L1308Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1308Bank {x : Fin 6 → ℝ} (hx : x ∈ L1308Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1308TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1309 -/

def L1309Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1309Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1309Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1309Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1309Cert : NLICert6 := mkRad2Cert L1309Lo L1309Hi L1309Cq L1309Wq

def L1309W : Fin 6 → PInt := rad2W L1309Cert

theorem L1309W_le : ∀ i, (L1309Cert.wq i).toQ ≤ (L1309W i).toQ := rad2W_le _

theorem L1309W_nonneg : ∀ i, 0 ≤ (L1309Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1309Wq i).toQ := by fin_cases i <;> norm_num [L1309Wq, QR.toQ]
  exact h

theorem L1309Shape : L1309Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1309Hlo : ∀ i, ((L1309Lo i).toQ : ℝ) ≤ ((L1309Cq i).toQ : ℝ) := by
  intro i
  have h : (L1309Lo i).toQ ≤ (L1309Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1309Hhi : ∀ i, ((L1309Cq i).toQ : ℝ) ≤ ((L1309Hi i).toQ : ℝ) := by
  intro i
  have h : (L1309Cq i).toQ ≤ (L1309Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1309Hwlo : ∀ i, ((L1309Cq i).toQ : ℝ) - ((L1309Lo i).toQ : ℝ) ≤ ((L1309Wq i).toQ : ℝ) := by
  intro i
  have h : (L1309Cq i).toQ - (L1309Lo i).toQ ≤ (L1309Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1309Hwhi : ∀ i, ((L1309Hi i).toQ : ℝ) - ((L1309Cq i).toQ : ℝ) ≤ ((L1309Wq i).toQ : ℝ) := by
  intro i
  have h : (L1309Hi i).toQ - (L1309Cq i).toQ ≤ (L1309Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1309Ctx : NLCtx L1309Cert :=
  mkCtx L1309Cert L1309Hlo L1309Hhi L1309Hwlo L1309Hwhi

/-- **The packed terminal accepts `L1309`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1309Term : pCheckTerm L1309W L1309Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1309TermPos : ∀ x ∈ L1309Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1309Ctx) L1309W_le L1309W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1309Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1309Shape pshapes_len)
    L1309Shape hpos hfoldPS L1309Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1309Bank {x : Fin 6 → ℝ} (hx : x ∈ L1309Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1309TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1310 -/

def L1310Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1310Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1310Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1310Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1310Cert : NLICert6 := mkRad2Cert L1310Lo L1310Hi L1310Cq L1310Wq

def L1310W : Fin 6 → PInt := rad2W L1310Cert

theorem L1310W_le : ∀ i, (L1310Cert.wq i).toQ ≤ (L1310W i).toQ := rad2W_le _

theorem L1310W_nonneg : ∀ i, 0 ≤ (L1310Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1310Wq i).toQ := by fin_cases i <;> norm_num [L1310Wq, QR.toQ]
  exact h

theorem L1310Shape : L1310Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1310Hlo : ∀ i, ((L1310Lo i).toQ : ℝ) ≤ ((L1310Cq i).toQ : ℝ) := by
  intro i
  have h : (L1310Lo i).toQ ≤ (L1310Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1310Hhi : ∀ i, ((L1310Cq i).toQ : ℝ) ≤ ((L1310Hi i).toQ : ℝ) := by
  intro i
  have h : (L1310Cq i).toQ ≤ (L1310Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1310Hwlo : ∀ i, ((L1310Cq i).toQ : ℝ) - ((L1310Lo i).toQ : ℝ) ≤ ((L1310Wq i).toQ : ℝ) := by
  intro i
  have h : (L1310Cq i).toQ - (L1310Lo i).toQ ≤ (L1310Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1310Hwhi : ∀ i, ((L1310Hi i).toQ : ℝ) - ((L1310Cq i).toQ : ℝ) ≤ ((L1310Wq i).toQ : ℝ) := by
  intro i
  have h : (L1310Hi i).toQ - (L1310Cq i).toQ ≤ (L1310Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1310Ctx : NLCtx L1310Cert :=
  mkCtx L1310Cert L1310Hlo L1310Hhi L1310Hwlo L1310Hwhi

/-- **The packed terminal accepts `L1310`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1310Term : pCheckTerm L1310W L1310Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1310TermPos : ∀ x ∈ L1310Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1310Ctx) L1310W_le L1310W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1310Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1310Shape pshapes_len)
    L1310Shape hpos hfoldPS L1310Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1310Bank {x : Fin 6 → ℝ} (hx : x ∈ L1310Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1310TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1311 -/

def L1311Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1311Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1311Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1311Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1311Cert : NLICert6 := mkRad2Cert L1311Lo L1311Hi L1311Cq L1311Wq

def L1311W : Fin 6 → PInt := rad2W L1311Cert

theorem L1311W_le : ∀ i, (L1311Cert.wq i).toQ ≤ (L1311W i).toQ := rad2W_le _

theorem L1311W_nonneg : ∀ i, 0 ≤ (L1311Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1311Wq i).toQ := by fin_cases i <;> norm_num [L1311Wq, QR.toQ]
  exact h

theorem L1311Shape : L1311Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1311Hlo : ∀ i, ((L1311Lo i).toQ : ℝ) ≤ ((L1311Cq i).toQ : ℝ) := by
  intro i
  have h : (L1311Lo i).toQ ≤ (L1311Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1311Hhi : ∀ i, ((L1311Cq i).toQ : ℝ) ≤ ((L1311Hi i).toQ : ℝ) := by
  intro i
  have h : (L1311Cq i).toQ ≤ (L1311Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1311Hwlo : ∀ i, ((L1311Cq i).toQ : ℝ) - ((L1311Lo i).toQ : ℝ) ≤ ((L1311Wq i).toQ : ℝ) := by
  intro i
  have h : (L1311Cq i).toQ - (L1311Lo i).toQ ≤ (L1311Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1311Hwhi : ∀ i, ((L1311Hi i).toQ : ℝ) - ((L1311Cq i).toQ : ℝ) ≤ ((L1311Wq i).toQ : ℝ) := by
  intro i
  have h : (L1311Hi i).toQ - (L1311Cq i).toQ ≤ (L1311Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1311Ctx : NLCtx L1311Cert :=
  mkCtx L1311Cert L1311Hlo L1311Hhi L1311Hwlo L1311Hwhi

/-- **The packed terminal accepts `L1311`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1311Term : pCheckTerm L1311W L1311Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1311TermPos : ∀ x ∈ L1311Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1311Ctx) L1311W_le L1311W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1311Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1311Shape pshapes_len)
    L1311Shape hpos hfoldPS L1311Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1311Bank {x : Fin 6 → ℝ} (hx : x ∈ L1311Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1311TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
