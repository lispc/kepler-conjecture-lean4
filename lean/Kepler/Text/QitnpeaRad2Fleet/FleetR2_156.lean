/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_156 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2496 -/

def L2496Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2496Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2496Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2496Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2496Cert : NLICert6 := mkRad2Cert L2496Lo L2496Hi L2496Cq L2496Wq

def L2496W : Fin 6 → PInt := rad2W L2496Cert

theorem L2496W_le : ∀ i, (L2496Cert.wq i).toQ ≤ (L2496W i).toQ := rad2W_le _

theorem L2496W_nonneg : ∀ i, 0 ≤ (L2496Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2496Wq i).toQ := by fin_cases i <;> norm_num [L2496Wq, QR.toQ]
  exact h

theorem L2496Shape : L2496Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2496Hlo : ∀ i, ((L2496Lo i).toQ : ℝ) ≤ ((L2496Cq i).toQ : ℝ) := by
  intro i
  have h : (L2496Lo i).toQ ≤ (L2496Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2496Hhi : ∀ i, ((L2496Cq i).toQ : ℝ) ≤ ((L2496Hi i).toQ : ℝ) := by
  intro i
  have h : (L2496Cq i).toQ ≤ (L2496Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2496Hwlo : ∀ i, ((L2496Cq i).toQ : ℝ) - ((L2496Lo i).toQ : ℝ) ≤ ((L2496Wq i).toQ : ℝ) := by
  intro i
  have h : (L2496Cq i).toQ - (L2496Lo i).toQ ≤ (L2496Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2496Hwhi : ∀ i, ((L2496Hi i).toQ : ℝ) - ((L2496Cq i).toQ : ℝ) ≤ ((L2496Wq i).toQ : ℝ) := by
  intro i
  have h : (L2496Hi i).toQ - (L2496Cq i).toQ ≤ (L2496Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2496Ctx : NLCtx L2496Cert :=
  mkCtx L2496Cert L2496Hlo L2496Hhi L2496Hwlo L2496Hwhi

/-- **The packed terminal accepts `L2496`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2496Term : pCheckTerm L2496W L2496Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2496TermPos : ∀ x ∈ L2496Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2496Ctx) L2496W_le L2496W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2496Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2496Shape pshapes_len)
    L2496Shape hpos hfoldPS L2496Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2496Bank {x : Fin 6 → ℝ} (hx : x ∈ L2496Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2496TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2497 -/

def L2497Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2497Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2497Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2497Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2497Cert : NLICert6 := mkRad2Cert L2497Lo L2497Hi L2497Cq L2497Wq

def L2497W : Fin 6 → PInt := rad2W L2497Cert

theorem L2497W_le : ∀ i, (L2497Cert.wq i).toQ ≤ (L2497W i).toQ := rad2W_le _

theorem L2497W_nonneg : ∀ i, 0 ≤ (L2497Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2497Wq i).toQ := by fin_cases i <;> norm_num [L2497Wq, QR.toQ]
  exact h

theorem L2497Shape : L2497Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2497Hlo : ∀ i, ((L2497Lo i).toQ : ℝ) ≤ ((L2497Cq i).toQ : ℝ) := by
  intro i
  have h : (L2497Lo i).toQ ≤ (L2497Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2497Hhi : ∀ i, ((L2497Cq i).toQ : ℝ) ≤ ((L2497Hi i).toQ : ℝ) := by
  intro i
  have h : (L2497Cq i).toQ ≤ (L2497Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2497Hwlo : ∀ i, ((L2497Cq i).toQ : ℝ) - ((L2497Lo i).toQ : ℝ) ≤ ((L2497Wq i).toQ : ℝ) := by
  intro i
  have h : (L2497Cq i).toQ - (L2497Lo i).toQ ≤ (L2497Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2497Hwhi : ∀ i, ((L2497Hi i).toQ : ℝ) - ((L2497Cq i).toQ : ℝ) ≤ ((L2497Wq i).toQ : ℝ) := by
  intro i
  have h : (L2497Hi i).toQ - (L2497Cq i).toQ ≤ (L2497Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2497Ctx : NLCtx L2497Cert :=
  mkCtx L2497Cert L2497Hlo L2497Hhi L2497Hwlo L2497Hwhi

/-- **The packed terminal accepts `L2497`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2497Term : pCheckTerm L2497W L2497Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2497TermPos : ∀ x ∈ L2497Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2497Ctx) L2497W_le L2497W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2497Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2497Shape pshapes_len)
    L2497Shape hpos hfoldPS L2497Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2497Bank {x : Fin 6 → ℝ} (hx : x ∈ L2497Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2497TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2498 -/

def L2498Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2498Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2498Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2498Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2498Cert : NLICert6 := mkRad2Cert L2498Lo L2498Hi L2498Cq L2498Wq

def L2498W : Fin 6 → PInt := rad2W L2498Cert

theorem L2498W_le : ∀ i, (L2498Cert.wq i).toQ ≤ (L2498W i).toQ := rad2W_le _

theorem L2498W_nonneg : ∀ i, 0 ≤ (L2498Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2498Wq i).toQ := by fin_cases i <;> norm_num [L2498Wq, QR.toQ]
  exact h

theorem L2498Shape : L2498Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2498Hlo : ∀ i, ((L2498Lo i).toQ : ℝ) ≤ ((L2498Cq i).toQ : ℝ) := by
  intro i
  have h : (L2498Lo i).toQ ≤ (L2498Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2498Hhi : ∀ i, ((L2498Cq i).toQ : ℝ) ≤ ((L2498Hi i).toQ : ℝ) := by
  intro i
  have h : (L2498Cq i).toQ ≤ (L2498Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2498Hwlo : ∀ i, ((L2498Cq i).toQ : ℝ) - ((L2498Lo i).toQ : ℝ) ≤ ((L2498Wq i).toQ : ℝ) := by
  intro i
  have h : (L2498Cq i).toQ - (L2498Lo i).toQ ≤ (L2498Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2498Hwhi : ∀ i, ((L2498Hi i).toQ : ℝ) - ((L2498Cq i).toQ : ℝ) ≤ ((L2498Wq i).toQ : ℝ) := by
  intro i
  have h : (L2498Hi i).toQ - (L2498Cq i).toQ ≤ (L2498Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2498Ctx : NLCtx L2498Cert :=
  mkCtx L2498Cert L2498Hlo L2498Hhi L2498Hwlo L2498Hwhi

/-- **The packed terminal accepts `L2498`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2498Term : pCheckTerm L2498W L2498Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2498TermPos : ∀ x ∈ L2498Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2498Ctx) L2498W_le L2498W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2498Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2498Shape pshapes_len)
    L2498Shape hpos hfoldPS L2498Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2498Bank {x : Fin 6 → ℝ} (hx : x ∈ L2498Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2498TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2499 -/

def L2499Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2499Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2499Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2499Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2499Cert : NLICert6 := mkRad2Cert L2499Lo L2499Hi L2499Cq L2499Wq

def L2499W : Fin 6 → PInt := rad2W L2499Cert

theorem L2499W_le : ∀ i, (L2499Cert.wq i).toQ ≤ (L2499W i).toQ := rad2W_le _

theorem L2499W_nonneg : ∀ i, 0 ≤ (L2499Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2499Wq i).toQ := by fin_cases i <;> norm_num [L2499Wq, QR.toQ]
  exact h

theorem L2499Shape : L2499Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2499Hlo : ∀ i, ((L2499Lo i).toQ : ℝ) ≤ ((L2499Cq i).toQ : ℝ) := by
  intro i
  have h : (L2499Lo i).toQ ≤ (L2499Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2499Hhi : ∀ i, ((L2499Cq i).toQ : ℝ) ≤ ((L2499Hi i).toQ : ℝ) := by
  intro i
  have h : (L2499Cq i).toQ ≤ (L2499Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2499Hwlo : ∀ i, ((L2499Cq i).toQ : ℝ) - ((L2499Lo i).toQ : ℝ) ≤ ((L2499Wq i).toQ : ℝ) := by
  intro i
  have h : (L2499Cq i).toQ - (L2499Lo i).toQ ≤ (L2499Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2499Hwhi : ∀ i, ((L2499Hi i).toQ : ℝ) - ((L2499Cq i).toQ : ℝ) ≤ ((L2499Wq i).toQ : ℝ) := by
  intro i
  have h : (L2499Hi i).toQ - (L2499Cq i).toQ ≤ (L2499Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2499Ctx : NLCtx L2499Cert :=
  mkCtx L2499Cert L2499Hlo L2499Hhi L2499Hwlo L2499Hwhi

/-- **The packed terminal accepts `L2499`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2499Term : pCheckTerm L2499W L2499Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2499TermPos : ∀ x ∈ L2499Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2499Ctx) L2499W_le L2499W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2499Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2499Shape pshapes_len)
    L2499Shape hpos hfoldPS L2499Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2499Bank {x : Fin 6 → ℝ} (hx : x ∈ L2499Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2499TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2500 -/

def L2500Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2500Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2500Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2500Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2500Cert : NLICert6 := mkRad2Cert L2500Lo L2500Hi L2500Cq L2500Wq

def L2500W : Fin 6 → PInt := rad2W L2500Cert

theorem L2500W_le : ∀ i, (L2500Cert.wq i).toQ ≤ (L2500W i).toQ := rad2W_le _

theorem L2500W_nonneg : ∀ i, 0 ≤ (L2500Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2500Wq i).toQ := by fin_cases i <;> norm_num [L2500Wq, QR.toQ]
  exact h

theorem L2500Shape : L2500Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2500Hlo : ∀ i, ((L2500Lo i).toQ : ℝ) ≤ ((L2500Cq i).toQ : ℝ) := by
  intro i
  have h : (L2500Lo i).toQ ≤ (L2500Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2500Hhi : ∀ i, ((L2500Cq i).toQ : ℝ) ≤ ((L2500Hi i).toQ : ℝ) := by
  intro i
  have h : (L2500Cq i).toQ ≤ (L2500Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2500Hwlo : ∀ i, ((L2500Cq i).toQ : ℝ) - ((L2500Lo i).toQ : ℝ) ≤ ((L2500Wq i).toQ : ℝ) := by
  intro i
  have h : (L2500Cq i).toQ - (L2500Lo i).toQ ≤ (L2500Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2500Hwhi : ∀ i, ((L2500Hi i).toQ : ℝ) - ((L2500Cq i).toQ : ℝ) ≤ ((L2500Wq i).toQ : ℝ) := by
  intro i
  have h : (L2500Hi i).toQ - (L2500Cq i).toQ ≤ (L2500Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2500Ctx : NLCtx L2500Cert :=
  mkCtx L2500Cert L2500Hlo L2500Hhi L2500Hwlo L2500Hwhi

/-- **The packed terminal accepts `L2500`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2500Term : pCheckTerm L2500W L2500Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2500TermPos : ∀ x ∈ L2500Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2500Ctx) L2500W_le L2500W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2500Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2500Shape pshapes_len)
    L2500Shape hpos hfoldPS L2500Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2500Bank {x : Fin 6 → ℝ} (hx : x ∈ L2500Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2500TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2501 -/

def L2501Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2501Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2501Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2501Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2501Cert : NLICert6 := mkRad2Cert L2501Lo L2501Hi L2501Cq L2501Wq

def L2501W : Fin 6 → PInt := rad2W L2501Cert

theorem L2501W_le : ∀ i, (L2501Cert.wq i).toQ ≤ (L2501W i).toQ := rad2W_le _

theorem L2501W_nonneg : ∀ i, 0 ≤ (L2501Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2501Wq i).toQ := by fin_cases i <;> norm_num [L2501Wq, QR.toQ]
  exact h

theorem L2501Shape : L2501Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2501Hlo : ∀ i, ((L2501Lo i).toQ : ℝ) ≤ ((L2501Cq i).toQ : ℝ) := by
  intro i
  have h : (L2501Lo i).toQ ≤ (L2501Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2501Hhi : ∀ i, ((L2501Cq i).toQ : ℝ) ≤ ((L2501Hi i).toQ : ℝ) := by
  intro i
  have h : (L2501Cq i).toQ ≤ (L2501Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2501Hwlo : ∀ i, ((L2501Cq i).toQ : ℝ) - ((L2501Lo i).toQ : ℝ) ≤ ((L2501Wq i).toQ : ℝ) := by
  intro i
  have h : (L2501Cq i).toQ - (L2501Lo i).toQ ≤ (L2501Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2501Hwhi : ∀ i, ((L2501Hi i).toQ : ℝ) - ((L2501Cq i).toQ : ℝ) ≤ ((L2501Wq i).toQ : ℝ) := by
  intro i
  have h : (L2501Hi i).toQ - (L2501Cq i).toQ ≤ (L2501Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2501Ctx : NLCtx L2501Cert :=
  mkCtx L2501Cert L2501Hlo L2501Hhi L2501Hwlo L2501Hwhi

/-- **The packed terminal accepts `L2501`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2501Term : pCheckTerm L2501W L2501Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2501TermPos : ∀ x ∈ L2501Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2501Ctx) L2501W_le L2501W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2501Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2501Shape pshapes_len)
    L2501Shape hpos hfoldPS L2501Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2501Bank {x : Fin 6 → ℝ} (hx : x ∈ L2501Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2501TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2502 -/

def L2502Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2502Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2502Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2502Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2502Cert : NLICert6 := mkRad2Cert L2502Lo L2502Hi L2502Cq L2502Wq

def L2502W : Fin 6 → PInt := rad2W L2502Cert

theorem L2502W_le : ∀ i, (L2502Cert.wq i).toQ ≤ (L2502W i).toQ := rad2W_le _

theorem L2502W_nonneg : ∀ i, 0 ≤ (L2502Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2502Wq i).toQ := by fin_cases i <;> norm_num [L2502Wq, QR.toQ]
  exact h

theorem L2502Shape : L2502Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2502Hlo : ∀ i, ((L2502Lo i).toQ : ℝ) ≤ ((L2502Cq i).toQ : ℝ) := by
  intro i
  have h : (L2502Lo i).toQ ≤ (L2502Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2502Hhi : ∀ i, ((L2502Cq i).toQ : ℝ) ≤ ((L2502Hi i).toQ : ℝ) := by
  intro i
  have h : (L2502Cq i).toQ ≤ (L2502Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2502Hwlo : ∀ i, ((L2502Cq i).toQ : ℝ) - ((L2502Lo i).toQ : ℝ) ≤ ((L2502Wq i).toQ : ℝ) := by
  intro i
  have h : (L2502Cq i).toQ - (L2502Lo i).toQ ≤ (L2502Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2502Hwhi : ∀ i, ((L2502Hi i).toQ : ℝ) - ((L2502Cq i).toQ : ℝ) ≤ ((L2502Wq i).toQ : ℝ) := by
  intro i
  have h : (L2502Hi i).toQ - (L2502Cq i).toQ ≤ (L2502Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2502Ctx : NLCtx L2502Cert :=
  mkCtx L2502Cert L2502Hlo L2502Hhi L2502Hwlo L2502Hwhi

/-- **The packed terminal accepts `L2502`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2502Term : pCheckTerm L2502W L2502Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2502TermPos : ∀ x ∈ L2502Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2502Ctx) L2502W_le L2502W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2502Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2502Shape pshapes_len)
    L2502Shape hpos hfoldPS L2502Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2502Bank {x : Fin 6 → ℝ} (hx : x ∈ L2502Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2502TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2503 -/

def L2503Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2503Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2503Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2503Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2503Cert : NLICert6 := mkRad2Cert L2503Lo L2503Hi L2503Cq L2503Wq

def L2503W : Fin 6 → PInt := rad2W L2503Cert

theorem L2503W_le : ∀ i, (L2503Cert.wq i).toQ ≤ (L2503W i).toQ := rad2W_le _

theorem L2503W_nonneg : ∀ i, 0 ≤ (L2503Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2503Wq i).toQ := by fin_cases i <;> norm_num [L2503Wq, QR.toQ]
  exact h

theorem L2503Shape : L2503Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2503Hlo : ∀ i, ((L2503Lo i).toQ : ℝ) ≤ ((L2503Cq i).toQ : ℝ) := by
  intro i
  have h : (L2503Lo i).toQ ≤ (L2503Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2503Hhi : ∀ i, ((L2503Cq i).toQ : ℝ) ≤ ((L2503Hi i).toQ : ℝ) := by
  intro i
  have h : (L2503Cq i).toQ ≤ (L2503Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2503Hwlo : ∀ i, ((L2503Cq i).toQ : ℝ) - ((L2503Lo i).toQ : ℝ) ≤ ((L2503Wq i).toQ : ℝ) := by
  intro i
  have h : (L2503Cq i).toQ - (L2503Lo i).toQ ≤ (L2503Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2503Hwhi : ∀ i, ((L2503Hi i).toQ : ℝ) - ((L2503Cq i).toQ : ℝ) ≤ ((L2503Wq i).toQ : ℝ) := by
  intro i
  have h : (L2503Hi i).toQ - (L2503Cq i).toQ ≤ (L2503Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2503Ctx : NLCtx L2503Cert :=
  mkCtx L2503Cert L2503Hlo L2503Hhi L2503Hwlo L2503Hwhi

/-- **The packed terminal accepts `L2503`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2503Term : pCheckTerm L2503W L2503Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2503TermPos : ∀ x ∈ L2503Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2503Ctx) L2503W_le L2503W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2503Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2503Shape pshapes_len)
    L2503Shape hpos hfoldPS L2503Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2503Bank {x : Fin 6 → ℝ} (hx : x ∈ L2503Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2503TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2504 -/

def L2504Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2504Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2504Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2504Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2504Cert : NLICert6 := mkRad2Cert L2504Lo L2504Hi L2504Cq L2504Wq

def L2504W : Fin 6 → PInt := rad2W L2504Cert

theorem L2504W_le : ∀ i, (L2504Cert.wq i).toQ ≤ (L2504W i).toQ := rad2W_le _

theorem L2504W_nonneg : ∀ i, 0 ≤ (L2504Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2504Wq i).toQ := by fin_cases i <;> norm_num [L2504Wq, QR.toQ]
  exact h

theorem L2504Shape : L2504Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2504Hlo : ∀ i, ((L2504Lo i).toQ : ℝ) ≤ ((L2504Cq i).toQ : ℝ) := by
  intro i
  have h : (L2504Lo i).toQ ≤ (L2504Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2504Hhi : ∀ i, ((L2504Cq i).toQ : ℝ) ≤ ((L2504Hi i).toQ : ℝ) := by
  intro i
  have h : (L2504Cq i).toQ ≤ (L2504Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2504Hwlo : ∀ i, ((L2504Cq i).toQ : ℝ) - ((L2504Lo i).toQ : ℝ) ≤ ((L2504Wq i).toQ : ℝ) := by
  intro i
  have h : (L2504Cq i).toQ - (L2504Lo i).toQ ≤ (L2504Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2504Hwhi : ∀ i, ((L2504Hi i).toQ : ℝ) - ((L2504Cq i).toQ : ℝ) ≤ ((L2504Wq i).toQ : ℝ) := by
  intro i
  have h : (L2504Hi i).toQ - (L2504Cq i).toQ ≤ (L2504Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2504Ctx : NLCtx L2504Cert :=
  mkCtx L2504Cert L2504Hlo L2504Hhi L2504Hwlo L2504Hwhi

/-- **The packed terminal accepts `L2504`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2504Term : pCheckTerm L2504W L2504Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2504TermPos : ∀ x ∈ L2504Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2504Ctx) L2504W_le L2504W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2504Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2504Shape pshapes_len)
    L2504Shape hpos hfoldPS L2504Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2504Bank {x : Fin 6 → ℝ} (hx : x ∈ L2504Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2504TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2505 -/

def L2505Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2505Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2505Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2505Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2505Cert : NLICert6 := mkRad2Cert L2505Lo L2505Hi L2505Cq L2505Wq

def L2505W : Fin 6 → PInt := rad2W L2505Cert

theorem L2505W_le : ∀ i, (L2505Cert.wq i).toQ ≤ (L2505W i).toQ := rad2W_le _

theorem L2505W_nonneg : ∀ i, 0 ≤ (L2505Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2505Wq i).toQ := by fin_cases i <;> norm_num [L2505Wq, QR.toQ]
  exact h

theorem L2505Shape : L2505Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2505Hlo : ∀ i, ((L2505Lo i).toQ : ℝ) ≤ ((L2505Cq i).toQ : ℝ) := by
  intro i
  have h : (L2505Lo i).toQ ≤ (L2505Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2505Hhi : ∀ i, ((L2505Cq i).toQ : ℝ) ≤ ((L2505Hi i).toQ : ℝ) := by
  intro i
  have h : (L2505Cq i).toQ ≤ (L2505Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2505Hwlo : ∀ i, ((L2505Cq i).toQ : ℝ) - ((L2505Lo i).toQ : ℝ) ≤ ((L2505Wq i).toQ : ℝ) := by
  intro i
  have h : (L2505Cq i).toQ - (L2505Lo i).toQ ≤ (L2505Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2505Hwhi : ∀ i, ((L2505Hi i).toQ : ℝ) - ((L2505Cq i).toQ : ℝ) ≤ ((L2505Wq i).toQ : ℝ) := by
  intro i
  have h : (L2505Hi i).toQ - (L2505Cq i).toQ ≤ (L2505Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2505Ctx : NLCtx L2505Cert :=
  mkCtx L2505Cert L2505Hlo L2505Hhi L2505Hwlo L2505Hwhi

/-- **The packed terminal accepts `L2505`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2505Term : pCheckTerm L2505W L2505Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2505TermPos : ∀ x ∈ L2505Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2505Ctx) L2505W_le L2505W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2505Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2505Shape pshapes_len)
    L2505Shape hpos hfoldPS L2505Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2505Bank {x : Fin 6 → ℝ} (hx : x ∈ L2505Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2505TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2506 -/

def L2506Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2506Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2506Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2506Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2506Cert : NLICert6 := mkRad2Cert L2506Lo L2506Hi L2506Cq L2506Wq

def L2506W : Fin 6 → PInt := rad2W L2506Cert

theorem L2506W_le : ∀ i, (L2506Cert.wq i).toQ ≤ (L2506W i).toQ := rad2W_le _

theorem L2506W_nonneg : ∀ i, 0 ≤ (L2506Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2506Wq i).toQ := by fin_cases i <;> norm_num [L2506Wq, QR.toQ]
  exact h

theorem L2506Shape : L2506Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2506Hlo : ∀ i, ((L2506Lo i).toQ : ℝ) ≤ ((L2506Cq i).toQ : ℝ) := by
  intro i
  have h : (L2506Lo i).toQ ≤ (L2506Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2506Hhi : ∀ i, ((L2506Cq i).toQ : ℝ) ≤ ((L2506Hi i).toQ : ℝ) := by
  intro i
  have h : (L2506Cq i).toQ ≤ (L2506Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2506Hwlo : ∀ i, ((L2506Cq i).toQ : ℝ) - ((L2506Lo i).toQ : ℝ) ≤ ((L2506Wq i).toQ : ℝ) := by
  intro i
  have h : (L2506Cq i).toQ - (L2506Lo i).toQ ≤ (L2506Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2506Hwhi : ∀ i, ((L2506Hi i).toQ : ℝ) - ((L2506Cq i).toQ : ℝ) ≤ ((L2506Wq i).toQ : ℝ) := by
  intro i
  have h : (L2506Hi i).toQ - (L2506Cq i).toQ ≤ (L2506Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2506Ctx : NLCtx L2506Cert :=
  mkCtx L2506Cert L2506Hlo L2506Hhi L2506Hwlo L2506Hwhi

/-- **The packed terminal accepts `L2506`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2506Term : pCheckTerm L2506W L2506Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2506TermPos : ∀ x ∈ L2506Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2506Ctx) L2506W_le L2506W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2506Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2506Shape pshapes_len)
    L2506Shape hpos hfoldPS L2506Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2506Bank {x : Fin 6 → ℝ} (hx : x ∈ L2506Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2506TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2507 -/

def L2507Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2507Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2507Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2507Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2507Cert : NLICert6 := mkRad2Cert L2507Lo L2507Hi L2507Cq L2507Wq

def L2507W : Fin 6 → PInt := rad2W L2507Cert

theorem L2507W_le : ∀ i, (L2507Cert.wq i).toQ ≤ (L2507W i).toQ := rad2W_le _

theorem L2507W_nonneg : ∀ i, 0 ≤ (L2507Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2507Wq i).toQ := by fin_cases i <;> norm_num [L2507Wq, QR.toQ]
  exact h

theorem L2507Shape : L2507Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2507Hlo : ∀ i, ((L2507Lo i).toQ : ℝ) ≤ ((L2507Cq i).toQ : ℝ) := by
  intro i
  have h : (L2507Lo i).toQ ≤ (L2507Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2507Hhi : ∀ i, ((L2507Cq i).toQ : ℝ) ≤ ((L2507Hi i).toQ : ℝ) := by
  intro i
  have h : (L2507Cq i).toQ ≤ (L2507Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2507Hwlo : ∀ i, ((L2507Cq i).toQ : ℝ) - ((L2507Lo i).toQ : ℝ) ≤ ((L2507Wq i).toQ : ℝ) := by
  intro i
  have h : (L2507Cq i).toQ - (L2507Lo i).toQ ≤ (L2507Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2507Hwhi : ∀ i, ((L2507Hi i).toQ : ℝ) - ((L2507Cq i).toQ : ℝ) ≤ ((L2507Wq i).toQ : ℝ) := by
  intro i
  have h : (L2507Hi i).toQ - (L2507Cq i).toQ ≤ (L2507Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2507Ctx : NLCtx L2507Cert :=
  mkCtx L2507Cert L2507Hlo L2507Hhi L2507Hwlo L2507Hwhi

/-- **The packed terminal accepts `L2507`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2507Term : pCheckTerm L2507W L2507Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2507TermPos : ∀ x ∈ L2507Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2507Ctx) L2507W_le L2507W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2507Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2507Shape pshapes_len)
    L2507Shape hpos hfoldPS L2507Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2507Bank {x : Fin 6 → ℝ} (hx : x ∈ L2507Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2507TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2508 -/

def L2508Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2508Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2508Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2508Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2508Cert : NLICert6 := mkRad2Cert L2508Lo L2508Hi L2508Cq L2508Wq

def L2508W : Fin 6 → PInt := rad2W L2508Cert

theorem L2508W_le : ∀ i, (L2508Cert.wq i).toQ ≤ (L2508W i).toQ := rad2W_le _

theorem L2508W_nonneg : ∀ i, 0 ≤ (L2508Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2508Wq i).toQ := by fin_cases i <;> norm_num [L2508Wq, QR.toQ]
  exact h

theorem L2508Shape : L2508Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2508Hlo : ∀ i, ((L2508Lo i).toQ : ℝ) ≤ ((L2508Cq i).toQ : ℝ) := by
  intro i
  have h : (L2508Lo i).toQ ≤ (L2508Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2508Hhi : ∀ i, ((L2508Cq i).toQ : ℝ) ≤ ((L2508Hi i).toQ : ℝ) := by
  intro i
  have h : (L2508Cq i).toQ ≤ (L2508Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2508Hwlo : ∀ i, ((L2508Cq i).toQ : ℝ) - ((L2508Lo i).toQ : ℝ) ≤ ((L2508Wq i).toQ : ℝ) := by
  intro i
  have h : (L2508Cq i).toQ - (L2508Lo i).toQ ≤ (L2508Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2508Hwhi : ∀ i, ((L2508Hi i).toQ : ℝ) - ((L2508Cq i).toQ : ℝ) ≤ ((L2508Wq i).toQ : ℝ) := by
  intro i
  have h : (L2508Hi i).toQ - (L2508Cq i).toQ ≤ (L2508Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2508Ctx : NLCtx L2508Cert :=
  mkCtx L2508Cert L2508Hlo L2508Hhi L2508Hwlo L2508Hwhi

/-- **The packed terminal accepts `L2508`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2508Term : pCheckTerm L2508W L2508Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2508TermPos : ∀ x ∈ L2508Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2508Ctx) L2508W_le L2508W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2508Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2508Shape pshapes_len)
    L2508Shape hpos hfoldPS L2508Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2508Bank {x : Fin 6 → ℝ} (hx : x ∈ L2508Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2508TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2509 -/

def L2509Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2509Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2509Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2509Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2509Cert : NLICert6 := mkRad2Cert L2509Lo L2509Hi L2509Cq L2509Wq

def L2509W : Fin 6 → PInt := rad2W L2509Cert

theorem L2509W_le : ∀ i, (L2509Cert.wq i).toQ ≤ (L2509W i).toQ := rad2W_le _

theorem L2509W_nonneg : ∀ i, 0 ≤ (L2509Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2509Wq i).toQ := by fin_cases i <;> norm_num [L2509Wq, QR.toQ]
  exact h

theorem L2509Shape : L2509Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2509Hlo : ∀ i, ((L2509Lo i).toQ : ℝ) ≤ ((L2509Cq i).toQ : ℝ) := by
  intro i
  have h : (L2509Lo i).toQ ≤ (L2509Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2509Hhi : ∀ i, ((L2509Cq i).toQ : ℝ) ≤ ((L2509Hi i).toQ : ℝ) := by
  intro i
  have h : (L2509Cq i).toQ ≤ (L2509Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2509Hwlo : ∀ i, ((L2509Cq i).toQ : ℝ) - ((L2509Lo i).toQ : ℝ) ≤ ((L2509Wq i).toQ : ℝ) := by
  intro i
  have h : (L2509Cq i).toQ - (L2509Lo i).toQ ≤ (L2509Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2509Hwhi : ∀ i, ((L2509Hi i).toQ : ℝ) - ((L2509Cq i).toQ : ℝ) ≤ ((L2509Wq i).toQ : ℝ) := by
  intro i
  have h : (L2509Hi i).toQ - (L2509Cq i).toQ ≤ (L2509Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2509Ctx : NLCtx L2509Cert :=
  mkCtx L2509Cert L2509Hlo L2509Hhi L2509Hwlo L2509Hwhi

/-- **The packed terminal accepts `L2509`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2509Term : pCheckTerm L2509W L2509Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2509TermPos : ∀ x ∈ L2509Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2509Ctx) L2509W_le L2509W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2509Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2509Shape pshapes_len)
    L2509Shape hpos hfoldPS L2509Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2509Bank {x : Fin 6 → ℝ} (hx : x ∈ L2509Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2509TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2510 -/

def L2510Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2510Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2510Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2510Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2510Cert : NLICert6 := mkRad2Cert L2510Lo L2510Hi L2510Cq L2510Wq

def L2510W : Fin 6 → PInt := rad2W L2510Cert

theorem L2510W_le : ∀ i, (L2510Cert.wq i).toQ ≤ (L2510W i).toQ := rad2W_le _

theorem L2510W_nonneg : ∀ i, 0 ≤ (L2510Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2510Wq i).toQ := by fin_cases i <;> norm_num [L2510Wq, QR.toQ]
  exact h

theorem L2510Shape : L2510Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2510Hlo : ∀ i, ((L2510Lo i).toQ : ℝ) ≤ ((L2510Cq i).toQ : ℝ) := by
  intro i
  have h : (L2510Lo i).toQ ≤ (L2510Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2510Hhi : ∀ i, ((L2510Cq i).toQ : ℝ) ≤ ((L2510Hi i).toQ : ℝ) := by
  intro i
  have h : (L2510Cq i).toQ ≤ (L2510Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2510Hwlo : ∀ i, ((L2510Cq i).toQ : ℝ) - ((L2510Lo i).toQ : ℝ) ≤ ((L2510Wq i).toQ : ℝ) := by
  intro i
  have h : (L2510Cq i).toQ - (L2510Lo i).toQ ≤ (L2510Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2510Hwhi : ∀ i, ((L2510Hi i).toQ : ℝ) - ((L2510Cq i).toQ : ℝ) ≤ ((L2510Wq i).toQ : ℝ) := by
  intro i
  have h : (L2510Hi i).toQ - (L2510Cq i).toQ ≤ (L2510Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2510Ctx : NLCtx L2510Cert :=
  mkCtx L2510Cert L2510Hlo L2510Hhi L2510Hwlo L2510Hwhi

/-- **The packed terminal accepts `L2510`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2510Term : pCheckTerm L2510W L2510Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2510TermPos : ∀ x ∈ L2510Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2510Ctx) L2510W_le L2510W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2510Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2510Shape pshapes_len)
    L2510Shape hpos hfoldPS L2510Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2510Bank {x : Fin 6 → ℝ} (hx : x ∈ L2510Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2510TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2511 -/

def L2511Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2511Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2511Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2511Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2511Cert : NLICert6 := mkRad2Cert L2511Lo L2511Hi L2511Cq L2511Wq

def L2511W : Fin 6 → PInt := rad2W L2511Cert

theorem L2511W_le : ∀ i, (L2511Cert.wq i).toQ ≤ (L2511W i).toQ := rad2W_le _

theorem L2511W_nonneg : ∀ i, 0 ≤ (L2511Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2511Wq i).toQ := by fin_cases i <;> norm_num [L2511Wq, QR.toQ]
  exact h

theorem L2511Shape : L2511Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2511Hlo : ∀ i, ((L2511Lo i).toQ : ℝ) ≤ ((L2511Cq i).toQ : ℝ) := by
  intro i
  have h : (L2511Lo i).toQ ≤ (L2511Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2511Hhi : ∀ i, ((L2511Cq i).toQ : ℝ) ≤ ((L2511Hi i).toQ : ℝ) := by
  intro i
  have h : (L2511Cq i).toQ ≤ (L2511Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2511Hwlo : ∀ i, ((L2511Cq i).toQ : ℝ) - ((L2511Lo i).toQ : ℝ) ≤ ((L2511Wq i).toQ : ℝ) := by
  intro i
  have h : (L2511Cq i).toQ - (L2511Lo i).toQ ≤ (L2511Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2511Hwhi : ∀ i, ((L2511Hi i).toQ : ℝ) - ((L2511Cq i).toQ : ℝ) ≤ ((L2511Wq i).toQ : ℝ) := by
  intro i
  have h : (L2511Hi i).toQ - (L2511Cq i).toQ ≤ (L2511Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2511Ctx : NLCtx L2511Cert :=
  mkCtx L2511Cert L2511Hlo L2511Hhi L2511Hwlo L2511Hwhi

/-- **The packed terminal accepts `L2511`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2511Term : pCheckTerm L2511W L2511Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2511TermPos : ∀ x ∈ L2511Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2511Ctx) L2511W_le L2511W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2511Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2511Shape pshapes_len)
    L2511Shape hpos hfoldPS L2511Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2511Bank {x : Fin 6 → ℝ} (hx : x ∈ L2511Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2511TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
