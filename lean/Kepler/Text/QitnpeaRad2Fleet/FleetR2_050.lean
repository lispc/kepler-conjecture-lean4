/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_050 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0800 -/

def L0800Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0800Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0800Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0800Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0800Cert : NLICert6 := mkRad2Cert L0800Lo L0800Hi L0800Cq L0800Wq

def L0800W : Fin 6 → PInt := rad2W L0800Cert

theorem L0800W_le : ∀ i, (L0800Cert.wq i).toQ ≤ (L0800W i).toQ := rad2W_le _

theorem L0800W_nonneg : ∀ i, 0 ≤ (L0800Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0800Wq i).toQ := by fin_cases i <;> norm_num [L0800Wq, QR.toQ]
  exact h

theorem L0800Shape : L0800Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0800Hlo : ∀ i, ((L0800Lo i).toQ : ℝ) ≤ ((L0800Cq i).toQ : ℝ) := by
  intro i
  have h : (L0800Lo i).toQ ≤ (L0800Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0800Hhi : ∀ i, ((L0800Cq i).toQ : ℝ) ≤ ((L0800Hi i).toQ : ℝ) := by
  intro i
  have h : (L0800Cq i).toQ ≤ (L0800Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0800Hwlo : ∀ i, ((L0800Cq i).toQ : ℝ) - ((L0800Lo i).toQ : ℝ) ≤ ((L0800Wq i).toQ : ℝ) := by
  intro i
  have h : (L0800Cq i).toQ - (L0800Lo i).toQ ≤ (L0800Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0800Hwhi : ∀ i, ((L0800Hi i).toQ : ℝ) - ((L0800Cq i).toQ : ℝ) ≤ ((L0800Wq i).toQ : ℝ) := by
  intro i
  have h : (L0800Hi i).toQ - (L0800Cq i).toQ ≤ (L0800Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0800Ctx : NLCtx L0800Cert :=
  mkCtx L0800Cert L0800Hlo L0800Hhi L0800Hwlo L0800Hwhi

/-- **The packed terminal accepts `L0800`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0800Term : pCheckTerm L0800W L0800Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0800TermPos : ∀ x ∈ L0800Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0800Ctx) L0800W_le L0800W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0800Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0800Shape pshapes_len)
    L0800Shape hpos hfoldPS L0800Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0800Bank {x : Fin 6 → ℝ} (hx : x ∈ L0800Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0800TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0801 -/

def L0801Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0801Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0801Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0801Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0801Cert : NLICert6 := mkRad2Cert L0801Lo L0801Hi L0801Cq L0801Wq

def L0801W : Fin 6 → PInt := rad2W L0801Cert

theorem L0801W_le : ∀ i, (L0801Cert.wq i).toQ ≤ (L0801W i).toQ := rad2W_le _

theorem L0801W_nonneg : ∀ i, 0 ≤ (L0801Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0801Wq i).toQ := by fin_cases i <;> norm_num [L0801Wq, QR.toQ]
  exact h

theorem L0801Shape : L0801Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0801Hlo : ∀ i, ((L0801Lo i).toQ : ℝ) ≤ ((L0801Cq i).toQ : ℝ) := by
  intro i
  have h : (L0801Lo i).toQ ≤ (L0801Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0801Hhi : ∀ i, ((L0801Cq i).toQ : ℝ) ≤ ((L0801Hi i).toQ : ℝ) := by
  intro i
  have h : (L0801Cq i).toQ ≤ (L0801Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0801Hwlo : ∀ i, ((L0801Cq i).toQ : ℝ) - ((L0801Lo i).toQ : ℝ) ≤ ((L0801Wq i).toQ : ℝ) := by
  intro i
  have h : (L0801Cq i).toQ - (L0801Lo i).toQ ≤ (L0801Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0801Hwhi : ∀ i, ((L0801Hi i).toQ : ℝ) - ((L0801Cq i).toQ : ℝ) ≤ ((L0801Wq i).toQ : ℝ) := by
  intro i
  have h : (L0801Hi i).toQ - (L0801Cq i).toQ ≤ (L0801Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0801Ctx : NLCtx L0801Cert :=
  mkCtx L0801Cert L0801Hlo L0801Hhi L0801Hwlo L0801Hwhi

/-- **The packed terminal accepts `L0801`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0801Term : pCheckTerm L0801W L0801Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0801TermPos : ∀ x ∈ L0801Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0801Ctx) L0801W_le L0801W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0801Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0801Shape pshapes_len)
    L0801Shape hpos hfoldPS L0801Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0801Bank {x : Fin 6 → ℝ} (hx : x ∈ L0801Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0801TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0802 -/

def L0802Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0802Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0802Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0802Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0802Cert : NLICert6 := mkRad2Cert L0802Lo L0802Hi L0802Cq L0802Wq

def L0802W : Fin 6 → PInt := rad2W L0802Cert

theorem L0802W_le : ∀ i, (L0802Cert.wq i).toQ ≤ (L0802W i).toQ := rad2W_le _

theorem L0802W_nonneg : ∀ i, 0 ≤ (L0802Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0802Wq i).toQ := by fin_cases i <;> norm_num [L0802Wq, QR.toQ]
  exact h

theorem L0802Shape : L0802Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0802Hlo : ∀ i, ((L0802Lo i).toQ : ℝ) ≤ ((L0802Cq i).toQ : ℝ) := by
  intro i
  have h : (L0802Lo i).toQ ≤ (L0802Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0802Hhi : ∀ i, ((L0802Cq i).toQ : ℝ) ≤ ((L0802Hi i).toQ : ℝ) := by
  intro i
  have h : (L0802Cq i).toQ ≤ (L0802Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0802Hwlo : ∀ i, ((L0802Cq i).toQ : ℝ) - ((L0802Lo i).toQ : ℝ) ≤ ((L0802Wq i).toQ : ℝ) := by
  intro i
  have h : (L0802Cq i).toQ - (L0802Lo i).toQ ≤ (L0802Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0802Hwhi : ∀ i, ((L0802Hi i).toQ : ℝ) - ((L0802Cq i).toQ : ℝ) ≤ ((L0802Wq i).toQ : ℝ) := by
  intro i
  have h : (L0802Hi i).toQ - (L0802Cq i).toQ ≤ (L0802Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0802Ctx : NLCtx L0802Cert :=
  mkCtx L0802Cert L0802Hlo L0802Hhi L0802Hwlo L0802Hwhi

/-- **The packed terminal accepts `L0802`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0802Term : pCheckTerm L0802W L0802Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0802TermPos : ∀ x ∈ L0802Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0802Ctx) L0802W_le L0802W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0802Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0802Shape pshapes_len)
    L0802Shape hpos hfoldPS L0802Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0802Bank {x : Fin 6 → ℝ} (hx : x ∈ L0802Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0802TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0803 -/

def L0803Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0803Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0803Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0803Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0803Cert : NLICert6 := mkRad2Cert L0803Lo L0803Hi L0803Cq L0803Wq

def L0803W : Fin 6 → PInt := rad2W L0803Cert

theorem L0803W_le : ∀ i, (L0803Cert.wq i).toQ ≤ (L0803W i).toQ := rad2W_le _

theorem L0803W_nonneg : ∀ i, 0 ≤ (L0803Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0803Wq i).toQ := by fin_cases i <;> norm_num [L0803Wq, QR.toQ]
  exact h

theorem L0803Shape : L0803Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0803Hlo : ∀ i, ((L0803Lo i).toQ : ℝ) ≤ ((L0803Cq i).toQ : ℝ) := by
  intro i
  have h : (L0803Lo i).toQ ≤ (L0803Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0803Hhi : ∀ i, ((L0803Cq i).toQ : ℝ) ≤ ((L0803Hi i).toQ : ℝ) := by
  intro i
  have h : (L0803Cq i).toQ ≤ (L0803Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0803Hwlo : ∀ i, ((L0803Cq i).toQ : ℝ) - ((L0803Lo i).toQ : ℝ) ≤ ((L0803Wq i).toQ : ℝ) := by
  intro i
  have h : (L0803Cq i).toQ - (L0803Lo i).toQ ≤ (L0803Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0803Hwhi : ∀ i, ((L0803Hi i).toQ : ℝ) - ((L0803Cq i).toQ : ℝ) ≤ ((L0803Wq i).toQ : ℝ) := by
  intro i
  have h : (L0803Hi i).toQ - (L0803Cq i).toQ ≤ (L0803Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0803Ctx : NLCtx L0803Cert :=
  mkCtx L0803Cert L0803Hlo L0803Hhi L0803Hwlo L0803Hwhi

/-- **The packed terminal accepts `L0803`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0803Term : pCheckTerm L0803W L0803Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0803TermPos : ∀ x ∈ L0803Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0803Ctx) L0803W_le L0803W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0803Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0803Shape pshapes_len)
    L0803Shape hpos hfoldPS L0803Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0803Bank {x : Fin 6 → ℝ} (hx : x ∈ L0803Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0803TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0804 -/

def L0804Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0804Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0804Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0804Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0804Cert : NLICert6 := mkRad2Cert L0804Lo L0804Hi L0804Cq L0804Wq

def L0804W : Fin 6 → PInt := rad2W L0804Cert

theorem L0804W_le : ∀ i, (L0804Cert.wq i).toQ ≤ (L0804W i).toQ := rad2W_le _

theorem L0804W_nonneg : ∀ i, 0 ≤ (L0804Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0804Wq i).toQ := by fin_cases i <;> norm_num [L0804Wq, QR.toQ]
  exact h

theorem L0804Shape : L0804Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0804Hlo : ∀ i, ((L0804Lo i).toQ : ℝ) ≤ ((L0804Cq i).toQ : ℝ) := by
  intro i
  have h : (L0804Lo i).toQ ≤ (L0804Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0804Hhi : ∀ i, ((L0804Cq i).toQ : ℝ) ≤ ((L0804Hi i).toQ : ℝ) := by
  intro i
  have h : (L0804Cq i).toQ ≤ (L0804Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0804Hwlo : ∀ i, ((L0804Cq i).toQ : ℝ) - ((L0804Lo i).toQ : ℝ) ≤ ((L0804Wq i).toQ : ℝ) := by
  intro i
  have h : (L0804Cq i).toQ - (L0804Lo i).toQ ≤ (L0804Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0804Hwhi : ∀ i, ((L0804Hi i).toQ : ℝ) - ((L0804Cq i).toQ : ℝ) ≤ ((L0804Wq i).toQ : ℝ) := by
  intro i
  have h : (L0804Hi i).toQ - (L0804Cq i).toQ ≤ (L0804Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0804Ctx : NLCtx L0804Cert :=
  mkCtx L0804Cert L0804Hlo L0804Hhi L0804Hwlo L0804Hwhi

/-- **The packed terminal accepts `L0804`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0804Term : pCheckTerm L0804W L0804Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0804TermPos : ∀ x ∈ L0804Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0804Ctx) L0804W_le L0804W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0804Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0804Shape pshapes_len)
    L0804Shape hpos hfoldPS L0804Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0804Bank {x : Fin 6 → ℝ} (hx : x ∈ L0804Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0804TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0805 -/

def L0805Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0805Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0805Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0805Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0805Cert : NLICert6 := mkRad2Cert L0805Lo L0805Hi L0805Cq L0805Wq

def L0805W : Fin 6 → PInt := rad2W L0805Cert

theorem L0805W_le : ∀ i, (L0805Cert.wq i).toQ ≤ (L0805W i).toQ := rad2W_le _

theorem L0805W_nonneg : ∀ i, 0 ≤ (L0805Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0805Wq i).toQ := by fin_cases i <;> norm_num [L0805Wq, QR.toQ]
  exact h

theorem L0805Shape : L0805Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0805Hlo : ∀ i, ((L0805Lo i).toQ : ℝ) ≤ ((L0805Cq i).toQ : ℝ) := by
  intro i
  have h : (L0805Lo i).toQ ≤ (L0805Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0805Hhi : ∀ i, ((L0805Cq i).toQ : ℝ) ≤ ((L0805Hi i).toQ : ℝ) := by
  intro i
  have h : (L0805Cq i).toQ ≤ (L0805Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0805Hwlo : ∀ i, ((L0805Cq i).toQ : ℝ) - ((L0805Lo i).toQ : ℝ) ≤ ((L0805Wq i).toQ : ℝ) := by
  intro i
  have h : (L0805Cq i).toQ - (L0805Lo i).toQ ≤ (L0805Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0805Hwhi : ∀ i, ((L0805Hi i).toQ : ℝ) - ((L0805Cq i).toQ : ℝ) ≤ ((L0805Wq i).toQ : ℝ) := by
  intro i
  have h : (L0805Hi i).toQ - (L0805Cq i).toQ ≤ (L0805Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0805Ctx : NLCtx L0805Cert :=
  mkCtx L0805Cert L0805Hlo L0805Hhi L0805Hwlo L0805Hwhi

/-- **The packed terminal accepts `L0805`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0805Term : pCheckTerm L0805W L0805Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0805TermPos : ∀ x ∈ L0805Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0805Ctx) L0805W_le L0805W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0805Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0805Shape pshapes_len)
    L0805Shape hpos hfoldPS L0805Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0805Bank {x : Fin 6 → ℝ} (hx : x ∈ L0805Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0805TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0806 -/

def L0806Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0806Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0806Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0806Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0806Cert : NLICert6 := mkRad2Cert L0806Lo L0806Hi L0806Cq L0806Wq

def L0806W : Fin 6 → PInt := rad2W L0806Cert

theorem L0806W_le : ∀ i, (L0806Cert.wq i).toQ ≤ (L0806W i).toQ := rad2W_le _

theorem L0806W_nonneg : ∀ i, 0 ≤ (L0806Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0806Wq i).toQ := by fin_cases i <;> norm_num [L0806Wq, QR.toQ]
  exact h

theorem L0806Shape : L0806Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0806Hlo : ∀ i, ((L0806Lo i).toQ : ℝ) ≤ ((L0806Cq i).toQ : ℝ) := by
  intro i
  have h : (L0806Lo i).toQ ≤ (L0806Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0806Hhi : ∀ i, ((L0806Cq i).toQ : ℝ) ≤ ((L0806Hi i).toQ : ℝ) := by
  intro i
  have h : (L0806Cq i).toQ ≤ (L0806Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0806Hwlo : ∀ i, ((L0806Cq i).toQ : ℝ) - ((L0806Lo i).toQ : ℝ) ≤ ((L0806Wq i).toQ : ℝ) := by
  intro i
  have h : (L0806Cq i).toQ - (L0806Lo i).toQ ≤ (L0806Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0806Hwhi : ∀ i, ((L0806Hi i).toQ : ℝ) - ((L0806Cq i).toQ : ℝ) ≤ ((L0806Wq i).toQ : ℝ) := by
  intro i
  have h : (L0806Hi i).toQ - (L0806Cq i).toQ ≤ (L0806Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0806Ctx : NLCtx L0806Cert :=
  mkCtx L0806Cert L0806Hlo L0806Hhi L0806Hwlo L0806Hwhi

/-- **The packed terminal accepts `L0806`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0806Term : pCheckTerm L0806W L0806Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0806TermPos : ∀ x ∈ L0806Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0806Ctx) L0806W_le L0806W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0806Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0806Shape pshapes_len)
    L0806Shape hpos hfoldPS L0806Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0806Bank {x : Fin 6 → ℝ} (hx : x ∈ L0806Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0806TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0807 -/

def L0807Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0807Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0807Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0807Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0807Cert : NLICert6 := mkRad2Cert L0807Lo L0807Hi L0807Cq L0807Wq

def L0807W : Fin 6 → PInt := rad2W L0807Cert

theorem L0807W_le : ∀ i, (L0807Cert.wq i).toQ ≤ (L0807W i).toQ := rad2W_le _

theorem L0807W_nonneg : ∀ i, 0 ≤ (L0807Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0807Wq i).toQ := by fin_cases i <;> norm_num [L0807Wq, QR.toQ]
  exact h

theorem L0807Shape : L0807Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0807Hlo : ∀ i, ((L0807Lo i).toQ : ℝ) ≤ ((L0807Cq i).toQ : ℝ) := by
  intro i
  have h : (L0807Lo i).toQ ≤ (L0807Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0807Hhi : ∀ i, ((L0807Cq i).toQ : ℝ) ≤ ((L0807Hi i).toQ : ℝ) := by
  intro i
  have h : (L0807Cq i).toQ ≤ (L0807Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0807Hwlo : ∀ i, ((L0807Cq i).toQ : ℝ) - ((L0807Lo i).toQ : ℝ) ≤ ((L0807Wq i).toQ : ℝ) := by
  intro i
  have h : (L0807Cq i).toQ - (L0807Lo i).toQ ≤ (L0807Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0807Hwhi : ∀ i, ((L0807Hi i).toQ : ℝ) - ((L0807Cq i).toQ : ℝ) ≤ ((L0807Wq i).toQ : ℝ) := by
  intro i
  have h : (L0807Hi i).toQ - (L0807Cq i).toQ ≤ (L0807Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0807Ctx : NLCtx L0807Cert :=
  mkCtx L0807Cert L0807Hlo L0807Hhi L0807Hwlo L0807Hwhi

/-- **The packed terminal accepts `L0807`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0807Term : pCheckTerm L0807W L0807Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0807TermPos : ∀ x ∈ L0807Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0807Ctx) L0807W_le L0807W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0807Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0807Shape pshapes_len)
    L0807Shape hpos hfoldPS L0807Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0807Bank {x : Fin 6 → ℝ} (hx : x ∈ L0807Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0807TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0808 -/

def L0808Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0808Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0808Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0808Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0808Cert : NLICert6 := mkRad2Cert L0808Lo L0808Hi L0808Cq L0808Wq

def L0808W : Fin 6 → PInt := rad2W L0808Cert

theorem L0808W_le : ∀ i, (L0808Cert.wq i).toQ ≤ (L0808W i).toQ := rad2W_le _

theorem L0808W_nonneg : ∀ i, 0 ≤ (L0808Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0808Wq i).toQ := by fin_cases i <;> norm_num [L0808Wq, QR.toQ]
  exact h

theorem L0808Shape : L0808Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0808Hlo : ∀ i, ((L0808Lo i).toQ : ℝ) ≤ ((L0808Cq i).toQ : ℝ) := by
  intro i
  have h : (L0808Lo i).toQ ≤ (L0808Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0808Hhi : ∀ i, ((L0808Cq i).toQ : ℝ) ≤ ((L0808Hi i).toQ : ℝ) := by
  intro i
  have h : (L0808Cq i).toQ ≤ (L0808Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0808Hwlo : ∀ i, ((L0808Cq i).toQ : ℝ) - ((L0808Lo i).toQ : ℝ) ≤ ((L0808Wq i).toQ : ℝ) := by
  intro i
  have h : (L0808Cq i).toQ - (L0808Lo i).toQ ≤ (L0808Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0808Hwhi : ∀ i, ((L0808Hi i).toQ : ℝ) - ((L0808Cq i).toQ : ℝ) ≤ ((L0808Wq i).toQ : ℝ) := by
  intro i
  have h : (L0808Hi i).toQ - (L0808Cq i).toQ ≤ (L0808Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0808Ctx : NLCtx L0808Cert :=
  mkCtx L0808Cert L0808Hlo L0808Hhi L0808Hwlo L0808Hwhi

/-- **The packed terminal accepts `L0808`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0808Term : pCheckTerm L0808W L0808Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0808TermPos : ∀ x ∈ L0808Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0808Ctx) L0808W_le L0808W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0808Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0808Shape pshapes_len)
    L0808Shape hpos hfoldPS L0808Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0808Bank {x : Fin 6 → ℝ} (hx : x ∈ L0808Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0808TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0809 -/

def L0809Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0809Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0809Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0809Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0809Cert : NLICert6 := mkRad2Cert L0809Lo L0809Hi L0809Cq L0809Wq

def L0809W : Fin 6 → PInt := rad2W L0809Cert

theorem L0809W_le : ∀ i, (L0809Cert.wq i).toQ ≤ (L0809W i).toQ := rad2W_le _

theorem L0809W_nonneg : ∀ i, 0 ≤ (L0809Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0809Wq i).toQ := by fin_cases i <;> norm_num [L0809Wq, QR.toQ]
  exact h

theorem L0809Shape : L0809Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0809Hlo : ∀ i, ((L0809Lo i).toQ : ℝ) ≤ ((L0809Cq i).toQ : ℝ) := by
  intro i
  have h : (L0809Lo i).toQ ≤ (L0809Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0809Hhi : ∀ i, ((L0809Cq i).toQ : ℝ) ≤ ((L0809Hi i).toQ : ℝ) := by
  intro i
  have h : (L0809Cq i).toQ ≤ (L0809Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0809Hwlo : ∀ i, ((L0809Cq i).toQ : ℝ) - ((L0809Lo i).toQ : ℝ) ≤ ((L0809Wq i).toQ : ℝ) := by
  intro i
  have h : (L0809Cq i).toQ - (L0809Lo i).toQ ≤ (L0809Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0809Hwhi : ∀ i, ((L0809Hi i).toQ : ℝ) - ((L0809Cq i).toQ : ℝ) ≤ ((L0809Wq i).toQ : ℝ) := by
  intro i
  have h : (L0809Hi i).toQ - (L0809Cq i).toQ ≤ (L0809Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0809Ctx : NLCtx L0809Cert :=
  mkCtx L0809Cert L0809Hlo L0809Hhi L0809Hwlo L0809Hwhi

/-- **The packed terminal accepts `L0809`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0809Term : pCheckTerm L0809W L0809Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0809TermPos : ∀ x ∈ L0809Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0809Ctx) L0809W_le L0809W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0809Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0809Shape pshapes_len)
    L0809Shape hpos hfoldPS L0809Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0809Bank {x : Fin 6 → ℝ} (hx : x ∈ L0809Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0809TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0810 -/

def L0810Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0810Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0810Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0810Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0810Cert : NLICert6 := mkRad2Cert L0810Lo L0810Hi L0810Cq L0810Wq

def L0810W : Fin 6 → PInt := rad2W L0810Cert

theorem L0810W_le : ∀ i, (L0810Cert.wq i).toQ ≤ (L0810W i).toQ := rad2W_le _

theorem L0810W_nonneg : ∀ i, 0 ≤ (L0810Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0810Wq i).toQ := by fin_cases i <;> norm_num [L0810Wq, QR.toQ]
  exact h

theorem L0810Shape : L0810Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0810Hlo : ∀ i, ((L0810Lo i).toQ : ℝ) ≤ ((L0810Cq i).toQ : ℝ) := by
  intro i
  have h : (L0810Lo i).toQ ≤ (L0810Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0810Hhi : ∀ i, ((L0810Cq i).toQ : ℝ) ≤ ((L0810Hi i).toQ : ℝ) := by
  intro i
  have h : (L0810Cq i).toQ ≤ (L0810Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0810Hwlo : ∀ i, ((L0810Cq i).toQ : ℝ) - ((L0810Lo i).toQ : ℝ) ≤ ((L0810Wq i).toQ : ℝ) := by
  intro i
  have h : (L0810Cq i).toQ - (L0810Lo i).toQ ≤ (L0810Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0810Hwhi : ∀ i, ((L0810Hi i).toQ : ℝ) - ((L0810Cq i).toQ : ℝ) ≤ ((L0810Wq i).toQ : ℝ) := by
  intro i
  have h : (L0810Hi i).toQ - (L0810Cq i).toQ ≤ (L0810Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0810Ctx : NLCtx L0810Cert :=
  mkCtx L0810Cert L0810Hlo L0810Hhi L0810Hwlo L0810Hwhi

/-- **The packed terminal accepts `L0810`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0810Term : pCheckTerm L0810W L0810Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0810TermPos : ∀ x ∈ L0810Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0810Ctx) L0810W_le L0810W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0810Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0810Shape pshapes_len)
    L0810Shape hpos hfoldPS L0810Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0810Bank {x : Fin 6 → ℝ} (hx : x ∈ L0810Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0810TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0811 -/

def L0811Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0811Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0811Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0811Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0811Cert : NLICert6 := mkRad2Cert L0811Lo L0811Hi L0811Cq L0811Wq

def L0811W : Fin 6 → PInt := rad2W L0811Cert

theorem L0811W_le : ∀ i, (L0811Cert.wq i).toQ ≤ (L0811W i).toQ := rad2W_le _

theorem L0811W_nonneg : ∀ i, 0 ≤ (L0811Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0811Wq i).toQ := by fin_cases i <;> norm_num [L0811Wq, QR.toQ]
  exact h

theorem L0811Shape : L0811Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0811Hlo : ∀ i, ((L0811Lo i).toQ : ℝ) ≤ ((L0811Cq i).toQ : ℝ) := by
  intro i
  have h : (L0811Lo i).toQ ≤ (L0811Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0811Hhi : ∀ i, ((L0811Cq i).toQ : ℝ) ≤ ((L0811Hi i).toQ : ℝ) := by
  intro i
  have h : (L0811Cq i).toQ ≤ (L0811Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0811Hwlo : ∀ i, ((L0811Cq i).toQ : ℝ) - ((L0811Lo i).toQ : ℝ) ≤ ((L0811Wq i).toQ : ℝ) := by
  intro i
  have h : (L0811Cq i).toQ - (L0811Lo i).toQ ≤ (L0811Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0811Hwhi : ∀ i, ((L0811Hi i).toQ : ℝ) - ((L0811Cq i).toQ : ℝ) ≤ ((L0811Wq i).toQ : ℝ) := by
  intro i
  have h : (L0811Hi i).toQ - (L0811Cq i).toQ ≤ (L0811Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0811Ctx : NLCtx L0811Cert :=
  mkCtx L0811Cert L0811Hlo L0811Hhi L0811Hwlo L0811Hwhi

/-- **The packed terminal accepts `L0811`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0811Term : pCheckTerm L0811W L0811Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0811TermPos : ∀ x ∈ L0811Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0811Ctx) L0811W_le L0811W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0811Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0811Shape pshapes_len)
    L0811Shape hpos hfoldPS L0811Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0811Bank {x : Fin 6 → ℝ} (hx : x ∈ L0811Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0811TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0812 -/

def L0812Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0812Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0812Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0812Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0812Cert : NLICert6 := mkRad2Cert L0812Lo L0812Hi L0812Cq L0812Wq

def L0812W : Fin 6 → PInt := rad2W L0812Cert

theorem L0812W_le : ∀ i, (L0812Cert.wq i).toQ ≤ (L0812W i).toQ := rad2W_le _

theorem L0812W_nonneg : ∀ i, 0 ≤ (L0812Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0812Wq i).toQ := by fin_cases i <;> norm_num [L0812Wq, QR.toQ]
  exact h

theorem L0812Shape : L0812Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0812Hlo : ∀ i, ((L0812Lo i).toQ : ℝ) ≤ ((L0812Cq i).toQ : ℝ) := by
  intro i
  have h : (L0812Lo i).toQ ≤ (L0812Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0812Hhi : ∀ i, ((L0812Cq i).toQ : ℝ) ≤ ((L0812Hi i).toQ : ℝ) := by
  intro i
  have h : (L0812Cq i).toQ ≤ (L0812Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0812Hwlo : ∀ i, ((L0812Cq i).toQ : ℝ) - ((L0812Lo i).toQ : ℝ) ≤ ((L0812Wq i).toQ : ℝ) := by
  intro i
  have h : (L0812Cq i).toQ - (L0812Lo i).toQ ≤ (L0812Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0812Hwhi : ∀ i, ((L0812Hi i).toQ : ℝ) - ((L0812Cq i).toQ : ℝ) ≤ ((L0812Wq i).toQ : ℝ) := by
  intro i
  have h : (L0812Hi i).toQ - (L0812Cq i).toQ ≤ (L0812Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0812Ctx : NLCtx L0812Cert :=
  mkCtx L0812Cert L0812Hlo L0812Hhi L0812Hwlo L0812Hwhi

/-- **The packed terminal accepts `L0812`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0812Term : pCheckTerm L0812W L0812Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0812TermPos : ∀ x ∈ L0812Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0812Ctx) L0812W_le L0812W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0812Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0812Shape pshapes_len)
    L0812Shape hpos hfoldPS L0812Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0812Bank {x : Fin 6 → ℝ} (hx : x ∈ L0812Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0812TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0813 -/

def L0813Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0813Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0813Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0813Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0813Cert : NLICert6 := mkRad2Cert L0813Lo L0813Hi L0813Cq L0813Wq

def L0813W : Fin 6 → PInt := rad2W L0813Cert

theorem L0813W_le : ∀ i, (L0813Cert.wq i).toQ ≤ (L0813W i).toQ := rad2W_le _

theorem L0813W_nonneg : ∀ i, 0 ≤ (L0813Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0813Wq i).toQ := by fin_cases i <;> norm_num [L0813Wq, QR.toQ]
  exact h

theorem L0813Shape : L0813Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0813Hlo : ∀ i, ((L0813Lo i).toQ : ℝ) ≤ ((L0813Cq i).toQ : ℝ) := by
  intro i
  have h : (L0813Lo i).toQ ≤ (L0813Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0813Hhi : ∀ i, ((L0813Cq i).toQ : ℝ) ≤ ((L0813Hi i).toQ : ℝ) := by
  intro i
  have h : (L0813Cq i).toQ ≤ (L0813Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0813Hwlo : ∀ i, ((L0813Cq i).toQ : ℝ) - ((L0813Lo i).toQ : ℝ) ≤ ((L0813Wq i).toQ : ℝ) := by
  intro i
  have h : (L0813Cq i).toQ - (L0813Lo i).toQ ≤ (L0813Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0813Hwhi : ∀ i, ((L0813Hi i).toQ : ℝ) - ((L0813Cq i).toQ : ℝ) ≤ ((L0813Wq i).toQ : ℝ) := by
  intro i
  have h : (L0813Hi i).toQ - (L0813Cq i).toQ ≤ (L0813Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0813Ctx : NLCtx L0813Cert :=
  mkCtx L0813Cert L0813Hlo L0813Hhi L0813Hwlo L0813Hwhi

/-- **The packed terminal accepts `L0813`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0813Term : pCheckTerm L0813W L0813Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0813TermPos : ∀ x ∈ L0813Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0813Ctx) L0813W_le L0813W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0813Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0813Shape pshapes_len)
    L0813Shape hpos hfoldPS L0813Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0813Bank {x : Fin 6 → ℝ} (hx : x ∈ L0813Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0813TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0814 -/

def L0814Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0814Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0814Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0814Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0814Cert : NLICert6 := mkRad2Cert L0814Lo L0814Hi L0814Cq L0814Wq

def L0814W : Fin 6 → PInt := rad2W L0814Cert

theorem L0814W_le : ∀ i, (L0814Cert.wq i).toQ ≤ (L0814W i).toQ := rad2W_le _

theorem L0814W_nonneg : ∀ i, 0 ≤ (L0814Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0814Wq i).toQ := by fin_cases i <;> norm_num [L0814Wq, QR.toQ]
  exact h

theorem L0814Shape : L0814Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0814Hlo : ∀ i, ((L0814Lo i).toQ : ℝ) ≤ ((L0814Cq i).toQ : ℝ) := by
  intro i
  have h : (L0814Lo i).toQ ≤ (L0814Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0814Hhi : ∀ i, ((L0814Cq i).toQ : ℝ) ≤ ((L0814Hi i).toQ : ℝ) := by
  intro i
  have h : (L0814Cq i).toQ ≤ (L0814Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0814Hwlo : ∀ i, ((L0814Cq i).toQ : ℝ) - ((L0814Lo i).toQ : ℝ) ≤ ((L0814Wq i).toQ : ℝ) := by
  intro i
  have h : (L0814Cq i).toQ - (L0814Lo i).toQ ≤ (L0814Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0814Hwhi : ∀ i, ((L0814Hi i).toQ : ℝ) - ((L0814Cq i).toQ : ℝ) ≤ ((L0814Wq i).toQ : ℝ) := by
  intro i
  have h : (L0814Hi i).toQ - (L0814Cq i).toQ ≤ (L0814Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0814Ctx : NLCtx L0814Cert :=
  mkCtx L0814Cert L0814Hlo L0814Hhi L0814Hwlo L0814Hwhi

/-- **The packed terminal accepts `L0814`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0814Term : pCheckTerm L0814W L0814Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0814TermPos : ∀ x ∈ L0814Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0814Ctx) L0814W_le L0814W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0814Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0814Shape pshapes_len)
    L0814Shape hpos hfoldPS L0814Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0814Bank {x : Fin 6 → ℝ} (hx : x ∈ L0814Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0814TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0815 -/

def L0815Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0815Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0815Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0815Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0815Cert : NLICert6 := mkRad2Cert L0815Lo L0815Hi L0815Cq L0815Wq

def L0815W : Fin 6 → PInt := rad2W L0815Cert

theorem L0815W_le : ∀ i, (L0815Cert.wq i).toQ ≤ (L0815W i).toQ := rad2W_le _

theorem L0815W_nonneg : ∀ i, 0 ≤ (L0815Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0815Wq i).toQ := by fin_cases i <;> norm_num [L0815Wq, QR.toQ]
  exact h

theorem L0815Shape : L0815Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0815Hlo : ∀ i, ((L0815Lo i).toQ : ℝ) ≤ ((L0815Cq i).toQ : ℝ) := by
  intro i
  have h : (L0815Lo i).toQ ≤ (L0815Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0815Hhi : ∀ i, ((L0815Cq i).toQ : ℝ) ≤ ((L0815Hi i).toQ : ℝ) := by
  intro i
  have h : (L0815Cq i).toQ ≤ (L0815Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0815Hwlo : ∀ i, ((L0815Cq i).toQ : ℝ) - ((L0815Lo i).toQ : ℝ) ≤ ((L0815Wq i).toQ : ℝ) := by
  intro i
  have h : (L0815Cq i).toQ - (L0815Lo i).toQ ≤ (L0815Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0815Hwhi : ∀ i, ((L0815Hi i).toQ : ℝ) - ((L0815Cq i).toQ : ℝ) ≤ ((L0815Wq i).toQ : ℝ) := by
  intro i
  have h : (L0815Hi i).toQ - (L0815Cq i).toQ ≤ (L0815Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0815Ctx : NLCtx L0815Cert :=
  mkCtx L0815Cert L0815Hlo L0815Hhi L0815Hwlo L0815Hwhi

/-- **The packed terminal accepts `L0815`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0815Term : pCheckTerm L0815W L0815Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0815TermPos : ∀ x ∈ L0815Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0815Ctx) L0815W_le L0815W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0815Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0815Shape pshapes_len)
    L0815Shape hpos hfoldPS L0815Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0815Bank {x : Fin 6 → ℝ} (hx : x ∈ L0815Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0815TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
