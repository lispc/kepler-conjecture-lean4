/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_153 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2448 -/

def L2448Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2448Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2448Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2448Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2448Cert : NLICert6 := mkRad2Cert L2448Lo L2448Hi L2448Cq L2448Wq

def L2448W : Fin 6 → PInt := rad2W L2448Cert

theorem L2448W_le : ∀ i, (L2448Cert.wq i).toQ ≤ (L2448W i).toQ := rad2W_le _

theorem L2448W_nonneg : ∀ i, 0 ≤ (L2448Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2448Wq i).toQ := by fin_cases i <;> norm_num [L2448Wq, QR.toQ]
  exact h

theorem L2448Shape : L2448Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2448Hlo : ∀ i, ((L2448Lo i).toQ : ℝ) ≤ ((L2448Cq i).toQ : ℝ) := by
  intro i
  have h : (L2448Lo i).toQ ≤ (L2448Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2448Hhi : ∀ i, ((L2448Cq i).toQ : ℝ) ≤ ((L2448Hi i).toQ : ℝ) := by
  intro i
  have h : (L2448Cq i).toQ ≤ (L2448Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2448Hwlo : ∀ i, ((L2448Cq i).toQ : ℝ) - ((L2448Lo i).toQ : ℝ) ≤ ((L2448Wq i).toQ : ℝ) := by
  intro i
  have h : (L2448Cq i).toQ - (L2448Lo i).toQ ≤ (L2448Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2448Hwhi : ∀ i, ((L2448Hi i).toQ : ℝ) - ((L2448Cq i).toQ : ℝ) ≤ ((L2448Wq i).toQ : ℝ) := by
  intro i
  have h : (L2448Hi i).toQ - (L2448Cq i).toQ ≤ (L2448Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2448Ctx : NLCtx L2448Cert :=
  mkCtx L2448Cert L2448Hlo L2448Hhi L2448Hwlo L2448Hwhi

/-- **The packed terminal accepts `L2448`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2448Term : pCheckTerm L2448W L2448Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2448TermPos : ∀ x ∈ L2448Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2448Ctx) L2448W_le L2448W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2448Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2448Shape pshapes_len)
    L2448Shape hpos hfoldPS L2448Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2448Bank {x : Fin 6 → ℝ} (hx : x ∈ L2448Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2448TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2449 -/

def L2449Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2449Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2449Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2449Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2449Cert : NLICert6 := mkRad2Cert L2449Lo L2449Hi L2449Cq L2449Wq

def L2449W : Fin 6 → PInt := rad2W L2449Cert

theorem L2449W_le : ∀ i, (L2449Cert.wq i).toQ ≤ (L2449W i).toQ := rad2W_le _

theorem L2449W_nonneg : ∀ i, 0 ≤ (L2449Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2449Wq i).toQ := by fin_cases i <;> norm_num [L2449Wq, QR.toQ]
  exact h

theorem L2449Shape : L2449Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2449Hlo : ∀ i, ((L2449Lo i).toQ : ℝ) ≤ ((L2449Cq i).toQ : ℝ) := by
  intro i
  have h : (L2449Lo i).toQ ≤ (L2449Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2449Hhi : ∀ i, ((L2449Cq i).toQ : ℝ) ≤ ((L2449Hi i).toQ : ℝ) := by
  intro i
  have h : (L2449Cq i).toQ ≤ (L2449Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2449Hwlo : ∀ i, ((L2449Cq i).toQ : ℝ) - ((L2449Lo i).toQ : ℝ) ≤ ((L2449Wq i).toQ : ℝ) := by
  intro i
  have h : (L2449Cq i).toQ - (L2449Lo i).toQ ≤ (L2449Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2449Hwhi : ∀ i, ((L2449Hi i).toQ : ℝ) - ((L2449Cq i).toQ : ℝ) ≤ ((L2449Wq i).toQ : ℝ) := by
  intro i
  have h : (L2449Hi i).toQ - (L2449Cq i).toQ ≤ (L2449Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2449Ctx : NLCtx L2449Cert :=
  mkCtx L2449Cert L2449Hlo L2449Hhi L2449Hwlo L2449Hwhi

/-- **The packed terminal accepts `L2449`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2449Term : pCheckTerm L2449W L2449Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2449TermPos : ∀ x ∈ L2449Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2449Ctx) L2449W_le L2449W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2449Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2449Shape pshapes_len)
    L2449Shape hpos hfoldPS L2449Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2449Bank {x : Fin 6 → ℝ} (hx : x ∈ L2449Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2449TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2450 -/

def L2450Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2450Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2450Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2450Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2450Cert : NLICert6 := mkRad2Cert L2450Lo L2450Hi L2450Cq L2450Wq

def L2450W : Fin 6 → PInt := rad2W L2450Cert

theorem L2450W_le : ∀ i, (L2450Cert.wq i).toQ ≤ (L2450W i).toQ := rad2W_le _

theorem L2450W_nonneg : ∀ i, 0 ≤ (L2450Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2450Wq i).toQ := by fin_cases i <;> norm_num [L2450Wq, QR.toQ]
  exact h

theorem L2450Shape : L2450Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2450Hlo : ∀ i, ((L2450Lo i).toQ : ℝ) ≤ ((L2450Cq i).toQ : ℝ) := by
  intro i
  have h : (L2450Lo i).toQ ≤ (L2450Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2450Hhi : ∀ i, ((L2450Cq i).toQ : ℝ) ≤ ((L2450Hi i).toQ : ℝ) := by
  intro i
  have h : (L2450Cq i).toQ ≤ (L2450Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2450Hwlo : ∀ i, ((L2450Cq i).toQ : ℝ) - ((L2450Lo i).toQ : ℝ) ≤ ((L2450Wq i).toQ : ℝ) := by
  intro i
  have h : (L2450Cq i).toQ - (L2450Lo i).toQ ≤ (L2450Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2450Hwhi : ∀ i, ((L2450Hi i).toQ : ℝ) - ((L2450Cq i).toQ : ℝ) ≤ ((L2450Wq i).toQ : ℝ) := by
  intro i
  have h : (L2450Hi i).toQ - (L2450Cq i).toQ ≤ (L2450Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2450Ctx : NLCtx L2450Cert :=
  mkCtx L2450Cert L2450Hlo L2450Hhi L2450Hwlo L2450Hwhi

/-- **The packed terminal accepts `L2450`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2450Term : pCheckTerm L2450W L2450Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2450TermPos : ∀ x ∈ L2450Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2450Ctx) L2450W_le L2450W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2450Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2450Shape pshapes_len)
    L2450Shape hpos hfoldPS L2450Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2450Bank {x : Fin 6 → ℝ} (hx : x ∈ L2450Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2450TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2451 -/

def L2451Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2451Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2451Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2451Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2451Cert : NLICert6 := mkRad2Cert L2451Lo L2451Hi L2451Cq L2451Wq

def L2451W : Fin 6 → PInt := rad2W L2451Cert

theorem L2451W_le : ∀ i, (L2451Cert.wq i).toQ ≤ (L2451W i).toQ := rad2W_le _

theorem L2451W_nonneg : ∀ i, 0 ≤ (L2451Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2451Wq i).toQ := by fin_cases i <;> norm_num [L2451Wq, QR.toQ]
  exact h

theorem L2451Shape : L2451Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2451Hlo : ∀ i, ((L2451Lo i).toQ : ℝ) ≤ ((L2451Cq i).toQ : ℝ) := by
  intro i
  have h : (L2451Lo i).toQ ≤ (L2451Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2451Hhi : ∀ i, ((L2451Cq i).toQ : ℝ) ≤ ((L2451Hi i).toQ : ℝ) := by
  intro i
  have h : (L2451Cq i).toQ ≤ (L2451Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2451Hwlo : ∀ i, ((L2451Cq i).toQ : ℝ) - ((L2451Lo i).toQ : ℝ) ≤ ((L2451Wq i).toQ : ℝ) := by
  intro i
  have h : (L2451Cq i).toQ - (L2451Lo i).toQ ≤ (L2451Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2451Hwhi : ∀ i, ((L2451Hi i).toQ : ℝ) - ((L2451Cq i).toQ : ℝ) ≤ ((L2451Wq i).toQ : ℝ) := by
  intro i
  have h : (L2451Hi i).toQ - (L2451Cq i).toQ ≤ (L2451Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2451Ctx : NLCtx L2451Cert :=
  mkCtx L2451Cert L2451Hlo L2451Hhi L2451Hwlo L2451Hwhi

/-- **The packed terminal accepts `L2451`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2451Term : pCheckTerm L2451W L2451Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2451TermPos : ∀ x ∈ L2451Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2451Ctx) L2451W_le L2451W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2451Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2451Shape pshapes_len)
    L2451Shape hpos hfoldPS L2451Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2451Bank {x : Fin 6 → ℝ} (hx : x ∈ L2451Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2451TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2452 -/

def L2452Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2452Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2452Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2452Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2452Cert : NLICert6 := mkRad2Cert L2452Lo L2452Hi L2452Cq L2452Wq

def L2452W : Fin 6 → PInt := rad2W L2452Cert

theorem L2452W_le : ∀ i, (L2452Cert.wq i).toQ ≤ (L2452W i).toQ := rad2W_le _

theorem L2452W_nonneg : ∀ i, 0 ≤ (L2452Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2452Wq i).toQ := by fin_cases i <;> norm_num [L2452Wq, QR.toQ]
  exact h

theorem L2452Shape : L2452Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2452Hlo : ∀ i, ((L2452Lo i).toQ : ℝ) ≤ ((L2452Cq i).toQ : ℝ) := by
  intro i
  have h : (L2452Lo i).toQ ≤ (L2452Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2452Hhi : ∀ i, ((L2452Cq i).toQ : ℝ) ≤ ((L2452Hi i).toQ : ℝ) := by
  intro i
  have h : (L2452Cq i).toQ ≤ (L2452Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2452Hwlo : ∀ i, ((L2452Cq i).toQ : ℝ) - ((L2452Lo i).toQ : ℝ) ≤ ((L2452Wq i).toQ : ℝ) := by
  intro i
  have h : (L2452Cq i).toQ - (L2452Lo i).toQ ≤ (L2452Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2452Hwhi : ∀ i, ((L2452Hi i).toQ : ℝ) - ((L2452Cq i).toQ : ℝ) ≤ ((L2452Wq i).toQ : ℝ) := by
  intro i
  have h : (L2452Hi i).toQ - (L2452Cq i).toQ ≤ (L2452Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2452Ctx : NLCtx L2452Cert :=
  mkCtx L2452Cert L2452Hlo L2452Hhi L2452Hwlo L2452Hwhi

/-- **The packed terminal accepts `L2452`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2452Term : pCheckTerm L2452W L2452Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2452TermPos : ∀ x ∈ L2452Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2452Ctx) L2452W_le L2452W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2452Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2452Shape pshapes_len)
    L2452Shape hpos hfoldPS L2452Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2452Bank {x : Fin 6 → ℝ} (hx : x ∈ L2452Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2452TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2453 -/

def L2453Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2453Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2453Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2453Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2453Cert : NLICert6 := mkRad2Cert L2453Lo L2453Hi L2453Cq L2453Wq

def L2453W : Fin 6 → PInt := rad2W L2453Cert

theorem L2453W_le : ∀ i, (L2453Cert.wq i).toQ ≤ (L2453W i).toQ := rad2W_le _

theorem L2453W_nonneg : ∀ i, 0 ≤ (L2453Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2453Wq i).toQ := by fin_cases i <;> norm_num [L2453Wq, QR.toQ]
  exact h

theorem L2453Shape : L2453Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2453Hlo : ∀ i, ((L2453Lo i).toQ : ℝ) ≤ ((L2453Cq i).toQ : ℝ) := by
  intro i
  have h : (L2453Lo i).toQ ≤ (L2453Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2453Hhi : ∀ i, ((L2453Cq i).toQ : ℝ) ≤ ((L2453Hi i).toQ : ℝ) := by
  intro i
  have h : (L2453Cq i).toQ ≤ (L2453Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2453Hwlo : ∀ i, ((L2453Cq i).toQ : ℝ) - ((L2453Lo i).toQ : ℝ) ≤ ((L2453Wq i).toQ : ℝ) := by
  intro i
  have h : (L2453Cq i).toQ - (L2453Lo i).toQ ≤ (L2453Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2453Hwhi : ∀ i, ((L2453Hi i).toQ : ℝ) - ((L2453Cq i).toQ : ℝ) ≤ ((L2453Wq i).toQ : ℝ) := by
  intro i
  have h : (L2453Hi i).toQ - (L2453Cq i).toQ ≤ (L2453Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2453Ctx : NLCtx L2453Cert :=
  mkCtx L2453Cert L2453Hlo L2453Hhi L2453Hwlo L2453Hwhi

/-- **The packed terminal accepts `L2453`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2453Term : pCheckTerm L2453W L2453Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2453TermPos : ∀ x ∈ L2453Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2453Ctx) L2453W_le L2453W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2453Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2453Shape pshapes_len)
    L2453Shape hpos hfoldPS L2453Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2453Bank {x : Fin 6 → ℝ} (hx : x ∈ L2453Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2453TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2454 -/

def L2454Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2454Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2454Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2454Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2454Cert : NLICert6 := mkRad2Cert L2454Lo L2454Hi L2454Cq L2454Wq

def L2454W : Fin 6 → PInt := rad2W L2454Cert

theorem L2454W_le : ∀ i, (L2454Cert.wq i).toQ ≤ (L2454W i).toQ := rad2W_le _

theorem L2454W_nonneg : ∀ i, 0 ≤ (L2454Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2454Wq i).toQ := by fin_cases i <;> norm_num [L2454Wq, QR.toQ]
  exact h

theorem L2454Shape : L2454Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2454Hlo : ∀ i, ((L2454Lo i).toQ : ℝ) ≤ ((L2454Cq i).toQ : ℝ) := by
  intro i
  have h : (L2454Lo i).toQ ≤ (L2454Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2454Hhi : ∀ i, ((L2454Cq i).toQ : ℝ) ≤ ((L2454Hi i).toQ : ℝ) := by
  intro i
  have h : (L2454Cq i).toQ ≤ (L2454Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2454Hwlo : ∀ i, ((L2454Cq i).toQ : ℝ) - ((L2454Lo i).toQ : ℝ) ≤ ((L2454Wq i).toQ : ℝ) := by
  intro i
  have h : (L2454Cq i).toQ - (L2454Lo i).toQ ≤ (L2454Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2454Hwhi : ∀ i, ((L2454Hi i).toQ : ℝ) - ((L2454Cq i).toQ : ℝ) ≤ ((L2454Wq i).toQ : ℝ) := by
  intro i
  have h : (L2454Hi i).toQ - (L2454Cq i).toQ ≤ (L2454Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2454Ctx : NLCtx L2454Cert :=
  mkCtx L2454Cert L2454Hlo L2454Hhi L2454Hwlo L2454Hwhi

/-- **The packed terminal accepts `L2454`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2454Term : pCheckTerm L2454W L2454Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2454TermPos : ∀ x ∈ L2454Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2454Ctx) L2454W_le L2454W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2454Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2454Shape pshapes_len)
    L2454Shape hpos hfoldPS L2454Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2454Bank {x : Fin 6 → ℝ} (hx : x ∈ L2454Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2454TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2455 -/

def L2455Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2455Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2455Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2455Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2455Cert : NLICert6 := mkRad2Cert L2455Lo L2455Hi L2455Cq L2455Wq

def L2455W : Fin 6 → PInt := rad2W L2455Cert

theorem L2455W_le : ∀ i, (L2455Cert.wq i).toQ ≤ (L2455W i).toQ := rad2W_le _

theorem L2455W_nonneg : ∀ i, 0 ≤ (L2455Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2455Wq i).toQ := by fin_cases i <;> norm_num [L2455Wq, QR.toQ]
  exact h

theorem L2455Shape : L2455Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2455Hlo : ∀ i, ((L2455Lo i).toQ : ℝ) ≤ ((L2455Cq i).toQ : ℝ) := by
  intro i
  have h : (L2455Lo i).toQ ≤ (L2455Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2455Hhi : ∀ i, ((L2455Cq i).toQ : ℝ) ≤ ((L2455Hi i).toQ : ℝ) := by
  intro i
  have h : (L2455Cq i).toQ ≤ (L2455Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2455Hwlo : ∀ i, ((L2455Cq i).toQ : ℝ) - ((L2455Lo i).toQ : ℝ) ≤ ((L2455Wq i).toQ : ℝ) := by
  intro i
  have h : (L2455Cq i).toQ - (L2455Lo i).toQ ≤ (L2455Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2455Hwhi : ∀ i, ((L2455Hi i).toQ : ℝ) - ((L2455Cq i).toQ : ℝ) ≤ ((L2455Wq i).toQ : ℝ) := by
  intro i
  have h : (L2455Hi i).toQ - (L2455Cq i).toQ ≤ (L2455Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2455Ctx : NLCtx L2455Cert :=
  mkCtx L2455Cert L2455Hlo L2455Hhi L2455Hwlo L2455Hwhi

/-- **The packed terminal accepts `L2455`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2455Term : pCheckTerm L2455W L2455Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2455TermPos : ∀ x ∈ L2455Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2455Ctx) L2455W_le L2455W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2455Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2455Shape pshapes_len)
    L2455Shape hpos hfoldPS L2455Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2455Bank {x : Fin 6 → ℝ} (hx : x ∈ L2455Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2455TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2456 -/

def L2456Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2456Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2456Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2456Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2456Cert : NLICert6 := mkRad2Cert L2456Lo L2456Hi L2456Cq L2456Wq

def L2456W : Fin 6 → PInt := rad2W L2456Cert

theorem L2456W_le : ∀ i, (L2456Cert.wq i).toQ ≤ (L2456W i).toQ := rad2W_le _

theorem L2456W_nonneg : ∀ i, 0 ≤ (L2456Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2456Wq i).toQ := by fin_cases i <;> norm_num [L2456Wq, QR.toQ]
  exact h

theorem L2456Shape : L2456Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2456Hlo : ∀ i, ((L2456Lo i).toQ : ℝ) ≤ ((L2456Cq i).toQ : ℝ) := by
  intro i
  have h : (L2456Lo i).toQ ≤ (L2456Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2456Hhi : ∀ i, ((L2456Cq i).toQ : ℝ) ≤ ((L2456Hi i).toQ : ℝ) := by
  intro i
  have h : (L2456Cq i).toQ ≤ (L2456Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2456Hwlo : ∀ i, ((L2456Cq i).toQ : ℝ) - ((L2456Lo i).toQ : ℝ) ≤ ((L2456Wq i).toQ : ℝ) := by
  intro i
  have h : (L2456Cq i).toQ - (L2456Lo i).toQ ≤ (L2456Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2456Hwhi : ∀ i, ((L2456Hi i).toQ : ℝ) - ((L2456Cq i).toQ : ℝ) ≤ ((L2456Wq i).toQ : ℝ) := by
  intro i
  have h : (L2456Hi i).toQ - (L2456Cq i).toQ ≤ (L2456Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2456Ctx : NLCtx L2456Cert :=
  mkCtx L2456Cert L2456Hlo L2456Hhi L2456Hwlo L2456Hwhi

/-- **The packed terminal accepts `L2456`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2456Term : pCheckTerm L2456W L2456Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2456TermPos : ∀ x ∈ L2456Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2456Ctx) L2456W_le L2456W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2456Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2456Shape pshapes_len)
    L2456Shape hpos hfoldPS L2456Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2456Bank {x : Fin 6 → ℝ} (hx : x ∈ L2456Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2456TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2457 -/

def L2457Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2457Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2457Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2457Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2457Cert : NLICert6 := mkRad2Cert L2457Lo L2457Hi L2457Cq L2457Wq

def L2457W : Fin 6 → PInt := rad2W L2457Cert

theorem L2457W_le : ∀ i, (L2457Cert.wq i).toQ ≤ (L2457W i).toQ := rad2W_le _

theorem L2457W_nonneg : ∀ i, 0 ≤ (L2457Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2457Wq i).toQ := by fin_cases i <;> norm_num [L2457Wq, QR.toQ]
  exact h

theorem L2457Shape : L2457Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2457Hlo : ∀ i, ((L2457Lo i).toQ : ℝ) ≤ ((L2457Cq i).toQ : ℝ) := by
  intro i
  have h : (L2457Lo i).toQ ≤ (L2457Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2457Hhi : ∀ i, ((L2457Cq i).toQ : ℝ) ≤ ((L2457Hi i).toQ : ℝ) := by
  intro i
  have h : (L2457Cq i).toQ ≤ (L2457Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2457Hwlo : ∀ i, ((L2457Cq i).toQ : ℝ) - ((L2457Lo i).toQ : ℝ) ≤ ((L2457Wq i).toQ : ℝ) := by
  intro i
  have h : (L2457Cq i).toQ - (L2457Lo i).toQ ≤ (L2457Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2457Hwhi : ∀ i, ((L2457Hi i).toQ : ℝ) - ((L2457Cq i).toQ : ℝ) ≤ ((L2457Wq i).toQ : ℝ) := by
  intro i
  have h : (L2457Hi i).toQ - (L2457Cq i).toQ ≤ (L2457Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2457Ctx : NLCtx L2457Cert :=
  mkCtx L2457Cert L2457Hlo L2457Hhi L2457Hwlo L2457Hwhi

/-- **The packed terminal accepts `L2457`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2457Term : pCheckTerm L2457W L2457Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2457TermPos : ∀ x ∈ L2457Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2457Ctx) L2457W_le L2457W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2457Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2457Shape pshapes_len)
    L2457Shape hpos hfoldPS L2457Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2457Bank {x : Fin 6 → ℝ} (hx : x ∈ L2457Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2457TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2458 -/

def L2458Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2458Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2458Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2458Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2458Cert : NLICert6 := mkRad2Cert L2458Lo L2458Hi L2458Cq L2458Wq

def L2458W : Fin 6 → PInt := rad2W L2458Cert

theorem L2458W_le : ∀ i, (L2458Cert.wq i).toQ ≤ (L2458W i).toQ := rad2W_le _

theorem L2458W_nonneg : ∀ i, 0 ≤ (L2458Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2458Wq i).toQ := by fin_cases i <;> norm_num [L2458Wq, QR.toQ]
  exact h

theorem L2458Shape : L2458Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2458Hlo : ∀ i, ((L2458Lo i).toQ : ℝ) ≤ ((L2458Cq i).toQ : ℝ) := by
  intro i
  have h : (L2458Lo i).toQ ≤ (L2458Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2458Hhi : ∀ i, ((L2458Cq i).toQ : ℝ) ≤ ((L2458Hi i).toQ : ℝ) := by
  intro i
  have h : (L2458Cq i).toQ ≤ (L2458Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2458Hwlo : ∀ i, ((L2458Cq i).toQ : ℝ) - ((L2458Lo i).toQ : ℝ) ≤ ((L2458Wq i).toQ : ℝ) := by
  intro i
  have h : (L2458Cq i).toQ - (L2458Lo i).toQ ≤ (L2458Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2458Hwhi : ∀ i, ((L2458Hi i).toQ : ℝ) - ((L2458Cq i).toQ : ℝ) ≤ ((L2458Wq i).toQ : ℝ) := by
  intro i
  have h : (L2458Hi i).toQ - (L2458Cq i).toQ ≤ (L2458Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2458Ctx : NLCtx L2458Cert :=
  mkCtx L2458Cert L2458Hlo L2458Hhi L2458Hwlo L2458Hwhi

/-- **The packed terminal accepts `L2458`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2458Term : pCheckTerm L2458W L2458Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2458TermPos : ∀ x ∈ L2458Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2458Ctx) L2458W_le L2458W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2458Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2458Shape pshapes_len)
    L2458Shape hpos hfoldPS L2458Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2458Bank {x : Fin 6 → ℝ} (hx : x ∈ L2458Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2458TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2459 -/

def L2459Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2459Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2459Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2459Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2459Cert : NLICert6 := mkRad2Cert L2459Lo L2459Hi L2459Cq L2459Wq

def L2459W : Fin 6 → PInt := rad2W L2459Cert

theorem L2459W_le : ∀ i, (L2459Cert.wq i).toQ ≤ (L2459W i).toQ := rad2W_le _

theorem L2459W_nonneg : ∀ i, 0 ≤ (L2459Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2459Wq i).toQ := by fin_cases i <;> norm_num [L2459Wq, QR.toQ]
  exact h

theorem L2459Shape : L2459Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2459Hlo : ∀ i, ((L2459Lo i).toQ : ℝ) ≤ ((L2459Cq i).toQ : ℝ) := by
  intro i
  have h : (L2459Lo i).toQ ≤ (L2459Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2459Hhi : ∀ i, ((L2459Cq i).toQ : ℝ) ≤ ((L2459Hi i).toQ : ℝ) := by
  intro i
  have h : (L2459Cq i).toQ ≤ (L2459Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2459Hwlo : ∀ i, ((L2459Cq i).toQ : ℝ) - ((L2459Lo i).toQ : ℝ) ≤ ((L2459Wq i).toQ : ℝ) := by
  intro i
  have h : (L2459Cq i).toQ - (L2459Lo i).toQ ≤ (L2459Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2459Hwhi : ∀ i, ((L2459Hi i).toQ : ℝ) - ((L2459Cq i).toQ : ℝ) ≤ ((L2459Wq i).toQ : ℝ) := by
  intro i
  have h : (L2459Hi i).toQ - (L2459Cq i).toQ ≤ (L2459Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2459Ctx : NLCtx L2459Cert :=
  mkCtx L2459Cert L2459Hlo L2459Hhi L2459Hwlo L2459Hwhi

/-- **The packed terminal accepts `L2459`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2459Term : pCheckTerm L2459W L2459Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2459TermPos : ∀ x ∈ L2459Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2459Ctx) L2459W_le L2459W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2459Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2459Shape pshapes_len)
    L2459Shape hpos hfoldPS L2459Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2459Bank {x : Fin 6 → ℝ} (hx : x ∈ L2459Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2459TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2460 -/

def L2460Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2460Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2460Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2460Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2460Cert : NLICert6 := mkRad2Cert L2460Lo L2460Hi L2460Cq L2460Wq

def L2460W : Fin 6 → PInt := rad2W L2460Cert

theorem L2460W_le : ∀ i, (L2460Cert.wq i).toQ ≤ (L2460W i).toQ := rad2W_le _

theorem L2460W_nonneg : ∀ i, 0 ≤ (L2460Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2460Wq i).toQ := by fin_cases i <;> norm_num [L2460Wq, QR.toQ]
  exact h

theorem L2460Shape : L2460Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2460Hlo : ∀ i, ((L2460Lo i).toQ : ℝ) ≤ ((L2460Cq i).toQ : ℝ) := by
  intro i
  have h : (L2460Lo i).toQ ≤ (L2460Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2460Hhi : ∀ i, ((L2460Cq i).toQ : ℝ) ≤ ((L2460Hi i).toQ : ℝ) := by
  intro i
  have h : (L2460Cq i).toQ ≤ (L2460Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2460Hwlo : ∀ i, ((L2460Cq i).toQ : ℝ) - ((L2460Lo i).toQ : ℝ) ≤ ((L2460Wq i).toQ : ℝ) := by
  intro i
  have h : (L2460Cq i).toQ - (L2460Lo i).toQ ≤ (L2460Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2460Hwhi : ∀ i, ((L2460Hi i).toQ : ℝ) - ((L2460Cq i).toQ : ℝ) ≤ ((L2460Wq i).toQ : ℝ) := by
  intro i
  have h : (L2460Hi i).toQ - (L2460Cq i).toQ ≤ (L2460Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2460Ctx : NLCtx L2460Cert :=
  mkCtx L2460Cert L2460Hlo L2460Hhi L2460Hwlo L2460Hwhi

/-- **The packed terminal accepts `L2460`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2460Term : pCheckTerm L2460W L2460Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2460TermPos : ∀ x ∈ L2460Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2460Ctx) L2460W_le L2460W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2460Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2460Shape pshapes_len)
    L2460Shape hpos hfoldPS L2460Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2460Bank {x : Fin 6 → ℝ} (hx : x ∈ L2460Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2460TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2461 -/

def L2461Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2461Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2461Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2461Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2461Cert : NLICert6 := mkRad2Cert L2461Lo L2461Hi L2461Cq L2461Wq

def L2461W : Fin 6 → PInt := rad2W L2461Cert

theorem L2461W_le : ∀ i, (L2461Cert.wq i).toQ ≤ (L2461W i).toQ := rad2W_le _

theorem L2461W_nonneg : ∀ i, 0 ≤ (L2461Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2461Wq i).toQ := by fin_cases i <;> norm_num [L2461Wq, QR.toQ]
  exact h

theorem L2461Shape : L2461Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2461Hlo : ∀ i, ((L2461Lo i).toQ : ℝ) ≤ ((L2461Cq i).toQ : ℝ) := by
  intro i
  have h : (L2461Lo i).toQ ≤ (L2461Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2461Hhi : ∀ i, ((L2461Cq i).toQ : ℝ) ≤ ((L2461Hi i).toQ : ℝ) := by
  intro i
  have h : (L2461Cq i).toQ ≤ (L2461Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2461Hwlo : ∀ i, ((L2461Cq i).toQ : ℝ) - ((L2461Lo i).toQ : ℝ) ≤ ((L2461Wq i).toQ : ℝ) := by
  intro i
  have h : (L2461Cq i).toQ - (L2461Lo i).toQ ≤ (L2461Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2461Hwhi : ∀ i, ((L2461Hi i).toQ : ℝ) - ((L2461Cq i).toQ : ℝ) ≤ ((L2461Wq i).toQ : ℝ) := by
  intro i
  have h : (L2461Hi i).toQ - (L2461Cq i).toQ ≤ (L2461Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2461Ctx : NLCtx L2461Cert :=
  mkCtx L2461Cert L2461Hlo L2461Hhi L2461Hwlo L2461Hwhi

/-- **The packed terminal accepts `L2461`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2461Term : pCheckTerm L2461W L2461Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2461TermPos : ∀ x ∈ L2461Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2461Ctx) L2461W_le L2461W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2461Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2461Shape pshapes_len)
    L2461Shape hpos hfoldPS L2461Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2461Bank {x : Fin 6 → ℝ} (hx : x ∈ L2461Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2461TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2462 -/

def L2462Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2462Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2462Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2462Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2462Cert : NLICert6 := mkRad2Cert L2462Lo L2462Hi L2462Cq L2462Wq

def L2462W : Fin 6 → PInt := rad2W L2462Cert

theorem L2462W_le : ∀ i, (L2462Cert.wq i).toQ ≤ (L2462W i).toQ := rad2W_le _

theorem L2462W_nonneg : ∀ i, 0 ≤ (L2462Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2462Wq i).toQ := by fin_cases i <;> norm_num [L2462Wq, QR.toQ]
  exact h

theorem L2462Shape : L2462Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2462Hlo : ∀ i, ((L2462Lo i).toQ : ℝ) ≤ ((L2462Cq i).toQ : ℝ) := by
  intro i
  have h : (L2462Lo i).toQ ≤ (L2462Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2462Hhi : ∀ i, ((L2462Cq i).toQ : ℝ) ≤ ((L2462Hi i).toQ : ℝ) := by
  intro i
  have h : (L2462Cq i).toQ ≤ (L2462Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2462Hwlo : ∀ i, ((L2462Cq i).toQ : ℝ) - ((L2462Lo i).toQ : ℝ) ≤ ((L2462Wq i).toQ : ℝ) := by
  intro i
  have h : (L2462Cq i).toQ - (L2462Lo i).toQ ≤ (L2462Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2462Hwhi : ∀ i, ((L2462Hi i).toQ : ℝ) - ((L2462Cq i).toQ : ℝ) ≤ ((L2462Wq i).toQ : ℝ) := by
  intro i
  have h : (L2462Hi i).toQ - (L2462Cq i).toQ ≤ (L2462Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2462Ctx : NLCtx L2462Cert :=
  mkCtx L2462Cert L2462Hlo L2462Hhi L2462Hwlo L2462Hwhi

/-- **The packed terminal accepts `L2462`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2462Term : pCheckTerm L2462W L2462Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2462TermPos : ∀ x ∈ L2462Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2462Ctx) L2462W_le L2462W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2462Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2462Shape pshapes_len)
    L2462Shape hpos hfoldPS L2462Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2462Bank {x : Fin 6 → ℝ} (hx : x ∈ L2462Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2462TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2463 -/

def L2463Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2463Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2463Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2463Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2463Cert : NLICert6 := mkRad2Cert L2463Lo L2463Hi L2463Cq L2463Wq

def L2463W : Fin 6 → PInt := rad2W L2463Cert

theorem L2463W_le : ∀ i, (L2463Cert.wq i).toQ ≤ (L2463W i).toQ := rad2W_le _

theorem L2463W_nonneg : ∀ i, 0 ≤ (L2463Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2463Wq i).toQ := by fin_cases i <;> norm_num [L2463Wq, QR.toQ]
  exact h

theorem L2463Shape : L2463Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2463Hlo : ∀ i, ((L2463Lo i).toQ : ℝ) ≤ ((L2463Cq i).toQ : ℝ) := by
  intro i
  have h : (L2463Lo i).toQ ≤ (L2463Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2463Hhi : ∀ i, ((L2463Cq i).toQ : ℝ) ≤ ((L2463Hi i).toQ : ℝ) := by
  intro i
  have h : (L2463Cq i).toQ ≤ (L2463Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2463Hwlo : ∀ i, ((L2463Cq i).toQ : ℝ) - ((L2463Lo i).toQ : ℝ) ≤ ((L2463Wq i).toQ : ℝ) := by
  intro i
  have h : (L2463Cq i).toQ - (L2463Lo i).toQ ≤ (L2463Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2463Hwhi : ∀ i, ((L2463Hi i).toQ : ℝ) - ((L2463Cq i).toQ : ℝ) ≤ ((L2463Wq i).toQ : ℝ) := by
  intro i
  have h : (L2463Hi i).toQ - (L2463Cq i).toQ ≤ (L2463Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2463Ctx : NLCtx L2463Cert :=
  mkCtx L2463Cert L2463Hlo L2463Hhi L2463Hwlo L2463Hwhi

/-- **The packed terminal accepts `L2463`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2463Term : pCheckTerm L2463W L2463Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2463TermPos : ∀ x ∈ L2463Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2463Ctx) L2463W_le L2463W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2463Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2463Shape pshapes_len)
    L2463Shape hpos hfoldPS L2463Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2463Bank {x : Fin 6 → ℝ} (hx : x ∈ L2463Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2463TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
