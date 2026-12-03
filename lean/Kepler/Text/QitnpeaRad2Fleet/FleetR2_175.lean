/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_175 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2800 -/

def L2800Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2800Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2800Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L2800Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2800Cert : NLICert6 := mkRad2Cert L2800Lo L2800Hi L2800Cq L2800Wq

def L2800W : Fin 6 → PInt := rad2W L2800Cert

theorem L2800W_le : ∀ i, (L2800Cert.wq i).toQ ≤ (L2800W i).toQ := rad2W_le _

theorem L2800W_nonneg : ∀ i, 0 ≤ (L2800Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2800Wq i).toQ := by fin_cases i <;> norm_num [L2800Wq, QR.toQ]
  exact h

theorem L2800Shape : L2800Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2800Hlo : ∀ i, ((L2800Lo i).toQ : ℝ) ≤ ((L2800Cq i).toQ : ℝ) := by
  intro i
  have h : (L2800Lo i).toQ ≤ (L2800Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2800Hhi : ∀ i, ((L2800Cq i).toQ : ℝ) ≤ ((L2800Hi i).toQ : ℝ) := by
  intro i
  have h : (L2800Cq i).toQ ≤ (L2800Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2800Hwlo : ∀ i, ((L2800Cq i).toQ : ℝ) - ((L2800Lo i).toQ : ℝ) ≤ ((L2800Wq i).toQ : ℝ) := by
  intro i
  have h : (L2800Cq i).toQ - (L2800Lo i).toQ ≤ (L2800Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2800Hwhi : ∀ i, ((L2800Hi i).toQ : ℝ) - ((L2800Cq i).toQ : ℝ) ≤ ((L2800Wq i).toQ : ℝ) := by
  intro i
  have h : (L2800Hi i).toQ - (L2800Cq i).toQ ≤ (L2800Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2800Ctx : NLCtx L2800Cert :=
  mkCtx L2800Cert L2800Hlo L2800Hhi L2800Hwlo L2800Hwhi

/-- **The packed terminal accepts `L2800`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2800Term : pCheckTerm L2800W L2800Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2800TermPos : ∀ x ∈ L2800Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2800Ctx) L2800W_le L2800W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2800Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2800Shape pshapes_len)
    L2800Shape hpos hfoldPS L2800Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2800Bank {x : Fin 6 → ℝ} (hx : x ∈ L2800Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2800TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2801 -/

def L2801Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2801Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2801Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L2801Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2801Cert : NLICert6 := mkRad2Cert L2801Lo L2801Hi L2801Cq L2801Wq

def L2801W : Fin 6 → PInt := rad2W L2801Cert

theorem L2801W_le : ∀ i, (L2801Cert.wq i).toQ ≤ (L2801W i).toQ := rad2W_le _

theorem L2801W_nonneg : ∀ i, 0 ≤ (L2801Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2801Wq i).toQ := by fin_cases i <;> norm_num [L2801Wq, QR.toQ]
  exact h

theorem L2801Shape : L2801Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2801Hlo : ∀ i, ((L2801Lo i).toQ : ℝ) ≤ ((L2801Cq i).toQ : ℝ) := by
  intro i
  have h : (L2801Lo i).toQ ≤ (L2801Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2801Hhi : ∀ i, ((L2801Cq i).toQ : ℝ) ≤ ((L2801Hi i).toQ : ℝ) := by
  intro i
  have h : (L2801Cq i).toQ ≤ (L2801Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2801Hwlo : ∀ i, ((L2801Cq i).toQ : ℝ) - ((L2801Lo i).toQ : ℝ) ≤ ((L2801Wq i).toQ : ℝ) := by
  intro i
  have h : (L2801Cq i).toQ - (L2801Lo i).toQ ≤ (L2801Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2801Hwhi : ∀ i, ((L2801Hi i).toQ : ℝ) - ((L2801Cq i).toQ : ℝ) ≤ ((L2801Wq i).toQ : ℝ) := by
  intro i
  have h : (L2801Hi i).toQ - (L2801Cq i).toQ ≤ (L2801Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2801Ctx : NLCtx L2801Cert :=
  mkCtx L2801Cert L2801Hlo L2801Hhi L2801Hwlo L2801Hwhi

/-- **The packed terminal accepts `L2801`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2801Term : pCheckTerm L2801W L2801Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2801TermPos : ∀ x ∈ L2801Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2801Ctx) L2801W_le L2801W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2801Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2801Shape pshapes_len)
    L2801Shape hpos hfoldPS L2801Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2801Bank {x : Fin 6 → ℝ} (hx : x ∈ L2801Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2801TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2802 -/

def L2802Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2802Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2802Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L2802Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2802Cert : NLICert6 := mkRad2Cert L2802Lo L2802Hi L2802Cq L2802Wq

def L2802W : Fin 6 → PInt := rad2W L2802Cert

theorem L2802W_le : ∀ i, (L2802Cert.wq i).toQ ≤ (L2802W i).toQ := rad2W_le _

theorem L2802W_nonneg : ∀ i, 0 ≤ (L2802Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2802Wq i).toQ := by fin_cases i <;> norm_num [L2802Wq, QR.toQ]
  exact h

theorem L2802Shape : L2802Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2802Hlo : ∀ i, ((L2802Lo i).toQ : ℝ) ≤ ((L2802Cq i).toQ : ℝ) := by
  intro i
  have h : (L2802Lo i).toQ ≤ (L2802Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2802Hhi : ∀ i, ((L2802Cq i).toQ : ℝ) ≤ ((L2802Hi i).toQ : ℝ) := by
  intro i
  have h : (L2802Cq i).toQ ≤ (L2802Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2802Hwlo : ∀ i, ((L2802Cq i).toQ : ℝ) - ((L2802Lo i).toQ : ℝ) ≤ ((L2802Wq i).toQ : ℝ) := by
  intro i
  have h : (L2802Cq i).toQ - (L2802Lo i).toQ ≤ (L2802Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2802Hwhi : ∀ i, ((L2802Hi i).toQ : ℝ) - ((L2802Cq i).toQ : ℝ) ≤ ((L2802Wq i).toQ : ℝ) := by
  intro i
  have h : (L2802Hi i).toQ - (L2802Cq i).toQ ≤ (L2802Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2802Ctx : NLCtx L2802Cert :=
  mkCtx L2802Cert L2802Hlo L2802Hhi L2802Hwlo L2802Hwhi

/-- **The packed terminal accepts `L2802`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2802Term : pCheckTerm L2802W L2802Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2802TermPos : ∀ x ∈ L2802Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2802Ctx) L2802W_le L2802W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2802Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2802Shape pshapes_len)
    L2802Shape hpos hfoldPS L2802Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2802Bank {x : Fin 6 → ℝ} (hx : x ∈ L2802Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2802TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2803 -/

def L2803Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2803Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2803Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2803Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2803Cert : NLICert6 := mkRad2Cert L2803Lo L2803Hi L2803Cq L2803Wq

def L2803W : Fin 6 → PInt := rad2W L2803Cert

theorem L2803W_le : ∀ i, (L2803Cert.wq i).toQ ≤ (L2803W i).toQ := rad2W_le _

theorem L2803W_nonneg : ∀ i, 0 ≤ (L2803Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2803Wq i).toQ := by fin_cases i <;> norm_num [L2803Wq, QR.toQ]
  exact h

theorem L2803Shape : L2803Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2803Hlo : ∀ i, ((L2803Lo i).toQ : ℝ) ≤ ((L2803Cq i).toQ : ℝ) := by
  intro i
  have h : (L2803Lo i).toQ ≤ (L2803Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2803Hhi : ∀ i, ((L2803Cq i).toQ : ℝ) ≤ ((L2803Hi i).toQ : ℝ) := by
  intro i
  have h : (L2803Cq i).toQ ≤ (L2803Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2803Hwlo : ∀ i, ((L2803Cq i).toQ : ℝ) - ((L2803Lo i).toQ : ℝ) ≤ ((L2803Wq i).toQ : ℝ) := by
  intro i
  have h : (L2803Cq i).toQ - (L2803Lo i).toQ ≤ (L2803Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2803Hwhi : ∀ i, ((L2803Hi i).toQ : ℝ) - ((L2803Cq i).toQ : ℝ) ≤ ((L2803Wq i).toQ : ℝ) := by
  intro i
  have h : (L2803Hi i).toQ - (L2803Cq i).toQ ≤ (L2803Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2803Ctx : NLCtx L2803Cert :=
  mkCtx L2803Cert L2803Hlo L2803Hhi L2803Hwlo L2803Hwhi

/-- **The packed terminal accepts `L2803`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2803Term : pCheckTerm L2803W L2803Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2803TermPos : ∀ x ∈ L2803Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2803Ctx) L2803W_le L2803W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2803Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2803Shape pshapes_len)
    L2803Shape hpos hfoldPS L2803Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2803Bank {x : Fin 6 → ℝ} (hx : x ∈ L2803Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2803TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2804 -/

def L2804Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2804Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2804Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2804Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2804Cert : NLICert6 := mkRad2Cert L2804Lo L2804Hi L2804Cq L2804Wq

def L2804W : Fin 6 → PInt := rad2W L2804Cert

theorem L2804W_le : ∀ i, (L2804Cert.wq i).toQ ≤ (L2804W i).toQ := rad2W_le _

theorem L2804W_nonneg : ∀ i, 0 ≤ (L2804Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2804Wq i).toQ := by fin_cases i <;> norm_num [L2804Wq, QR.toQ]
  exact h

theorem L2804Shape : L2804Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2804Hlo : ∀ i, ((L2804Lo i).toQ : ℝ) ≤ ((L2804Cq i).toQ : ℝ) := by
  intro i
  have h : (L2804Lo i).toQ ≤ (L2804Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2804Hhi : ∀ i, ((L2804Cq i).toQ : ℝ) ≤ ((L2804Hi i).toQ : ℝ) := by
  intro i
  have h : (L2804Cq i).toQ ≤ (L2804Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2804Hwlo : ∀ i, ((L2804Cq i).toQ : ℝ) - ((L2804Lo i).toQ : ℝ) ≤ ((L2804Wq i).toQ : ℝ) := by
  intro i
  have h : (L2804Cq i).toQ - (L2804Lo i).toQ ≤ (L2804Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2804Hwhi : ∀ i, ((L2804Hi i).toQ : ℝ) - ((L2804Cq i).toQ : ℝ) ≤ ((L2804Wq i).toQ : ℝ) := by
  intro i
  have h : (L2804Hi i).toQ - (L2804Cq i).toQ ≤ (L2804Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2804Ctx : NLCtx L2804Cert :=
  mkCtx L2804Cert L2804Hlo L2804Hhi L2804Hwlo L2804Hwhi

/-- **The packed terminal accepts `L2804`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2804Term : pCheckTerm L2804W L2804Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2804TermPos : ∀ x ∈ L2804Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2804Ctx) L2804W_le L2804W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2804Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2804Shape pshapes_len)
    L2804Shape hpos hfoldPS L2804Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2804Bank {x : Fin 6 → ℝ} (hx : x ∈ L2804Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2804TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2805 -/

def L2805Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2805Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2805Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2805Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2805Cert : NLICert6 := mkRad2Cert L2805Lo L2805Hi L2805Cq L2805Wq

def L2805W : Fin 6 → PInt := rad2W L2805Cert

theorem L2805W_le : ∀ i, (L2805Cert.wq i).toQ ≤ (L2805W i).toQ := rad2W_le _

theorem L2805W_nonneg : ∀ i, 0 ≤ (L2805Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2805Wq i).toQ := by fin_cases i <;> norm_num [L2805Wq, QR.toQ]
  exact h

theorem L2805Shape : L2805Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2805Hlo : ∀ i, ((L2805Lo i).toQ : ℝ) ≤ ((L2805Cq i).toQ : ℝ) := by
  intro i
  have h : (L2805Lo i).toQ ≤ (L2805Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2805Hhi : ∀ i, ((L2805Cq i).toQ : ℝ) ≤ ((L2805Hi i).toQ : ℝ) := by
  intro i
  have h : (L2805Cq i).toQ ≤ (L2805Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2805Hwlo : ∀ i, ((L2805Cq i).toQ : ℝ) - ((L2805Lo i).toQ : ℝ) ≤ ((L2805Wq i).toQ : ℝ) := by
  intro i
  have h : (L2805Cq i).toQ - (L2805Lo i).toQ ≤ (L2805Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2805Hwhi : ∀ i, ((L2805Hi i).toQ : ℝ) - ((L2805Cq i).toQ : ℝ) ≤ ((L2805Wq i).toQ : ℝ) := by
  intro i
  have h : (L2805Hi i).toQ - (L2805Cq i).toQ ≤ (L2805Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2805Ctx : NLCtx L2805Cert :=
  mkCtx L2805Cert L2805Hlo L2805Hhi L2805Hwlo L2805Hwhi

/-- **The packed terminal accepts `L2805`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2805Term : pCheckTerm L2805W L2805Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2805TermPos : ∀ x ∈ L2805Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2805Ctx) L2805W_le L2805W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2805Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2805Shape pshapes_len)
    L2805Shape hpos hfoldPS L2805Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2805Bank {x : Fin 6 → ℝ} (hx : x ∈ L2805Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2805TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2806 -/

def L2806Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2806Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2806Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2806Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2806Cert : NLICert6 := mkRad2Cert L2806Lo L2806Hi L2806Cq L2806Wq

def L2806W : Fin 6 → PInt := rad2W L2806Cert

theorem L2806W_le : ∀ i, (L2806Cert.wq i).toQ ≤ (L2806W i).toQ := rad2W_le _

theorem L2806W_nonneg : ∀ i, 0 ≤ (L2806Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2806Wq i).toQ := by fin_cases i <;> norm_num [L2806Wq, QR.toQ]
  exact h

theorem L2806Shape : L2806Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2806Hlo : ∀ i, ((L2806Lo i).toQ : ℝ) ≤ ((L2806Cq i).toQ : ℝ) := by
  intro i
  have h : (L2806Lo i).toQ ≤ (L2806Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2806Hhi : ∀ i, ((L2806Cq i).toQ : ℝ) ≤ ((L2806Hi i).toQ : ℝ) := by
  intro i
  have h : (L2806Cq i).toQ ≤ (L2806Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2806Hwlo : ∀ i, ((L2806Cq i).toQ : ℝ) - ((L2806Lo i).toQ : ℝ) ≤ ((L2806Wq i).toQ : ℝ) := by
  intro i
  have h : (L2806Cq i).toQ - (L2806Lo i).toQ ≤ (L2806Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2806Hwhi : ∀ i, ((L2806Hi i).toQ : ℝ) - ((L2806Cq i).toQ : ℝ) ≤ ((L2806Wq i).toQ : ℝ) := by
  intro i
  have h : (L2806Hi i).toQ - (L2806Cq i).toQ ≤ (L2806Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2806Ctx : NLCtx L2806Cert :=
  mkCtx L2806Cert L2806Hlo L2806Hhi L2806Hwlo L2806Hwhi

/-- **The packed terminal accepts `L2806`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2806Term : pCheckTerm L2806W L2806Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2806TermPos : ∀ x ∈ L2806Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2806Ctx) L2806W_le L2806W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2806Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2806Shape pshapes_len)
    L2806Shape hpos hfoldPS L2806Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2806Bank {x : Fin 6 → ℝ} (hx : x ∈ L2806Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2806TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2807 -/

def L2807Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2807Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2807Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2807Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2807Cert : NLICert6 := mkRad2Cert L2807Lo L2807Hi L2807Cq L2807Wq

def L2807W : Fin 6 → PInt := rad2W L2807Cert

theorem L2807W_le : ∀ i, (L2807Cert.wq i).toQ ≤ (L2807W i).toQ := rad2W_le _

theorem L2807W_nonneg : ∀ i, 0 ≤ (L2807Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2807Wq i).toQ := by fin_cases i <;> norm_num [L2807Wq, QR.toQ]
  exact h

theorem L2807Shape : L2807Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2807Hlo : ∀ i, ((L2807Lo i).toQ : ℝ) ≤ ((L2807Cq i).toQ : ℝ) := by
  intro i
  have h : (L2807Lo i).toQ ≤ (L2807Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2807Hhi : ∀ i, ((L2807Cq i).toQ : ℝ) ≤ ((L2807Hi i).toQ : ℝ) := by
  intro i
  have h : (L2807Cq i).toQ ≤ (L2807Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2807Hwlo : ∀ i, ((L2807Cq i).toQ : ℝ) - ((L2807Lo i).toQ : ℝ) ≤ ((L2807Wq i).toQ : ℝ) := by
  intro i
  have h : (L2807Cq i).toQ - (L2807Lo i).toQ ≤ (L2807Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2807Hwhi : ∀ i, ((L2807Hi i).toQ : ℝ) - ((L2807Cq i).toQ : ℝ) ≤ ((L2807Wq i).toQ : ℝ) := by
  intro i
  have h : (L2807Hi i).toQ - (L2807Cq i).toQ ≤ (L2807Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2807Ctx : NLCtx L2807Cert :=
  mkCtx L2807Cert L2807Hlo L2807Hhi L2807Hwlo L2807Hwhi

/-- **The packed terminal accepts `L2807`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2807Term : pCheckTerm L2807W L2807Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2807TermPos : ∀ x ∈ L2807Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2807Ctx) L2807W_le L2807W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2807Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2807Shape pshapes_len)
    L2807Shape hpos hfoldPS L2807Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2807Bank {x : Fin 6 → ℝ} (hx : x ∈ L2807Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2807TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2808 -/

def L2808Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2808Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2808Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2808Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2808Cert : NLICert6 := mkRad2Cert L2808Lo L2808Hi L2808Cq L2808Wq

def L2808W : Fin 6 → PInt := rad2W L2808Cert

theorem L2808W_le : ∀ i, (L2808Cert.wq i).toQ ≤ (L2808W i).toQ := rad2W_le _

theorem L2808W_nonneg : ∀ i, 0 ≤ (L2808Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2808Wq i).toQ := by fin_cases i <;> norm_num [L2808Wq, QR.toQ]
  exact h

theorem L2808Shape : L2808Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2808Hlo : ∀ i, ((L2808Lo i).toQ : ℝ) ≤ ((L2808Cq i).toQ : ℝ) := by
  intro i
  have h : (L2808Lo i).toQ ≤ (L2808Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2808Hhi : ∀ i, ((L2808Cq i).toQ : ℝ) ≤ ((L2808Hi i).toQ : ℝ) := by
  intro i
  have h : (L2808Cq i).toQ ≤ (L2808Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2808Hwlo : ∀ i, ((L2808Cq i).toQ : ℝ) - ((L2808Lo i).toQ : ℝ) ≤ ((L2808Wq i).toQ : ℝ) := by
  intro i
  have h : (L2808Cq i).toQ - (L2808Lo i).toQ ≤ (L2808Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2808Hwhi : ∀ i, ((L2808Hi i).toQ : ℝ) - ((L2808Cq i).toQ : ℝ) ≤ ((L2808Wq i).toQ : ℝ) := by
  intro i
  have h : (L2808Hi i).toQ - (L2808Cq i).toQ ≤ (L2808Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2808Ctx : NLCtx L2808Cert :=
  mkCtx L2808Cert L2808Hlo L2808Hhi L2808Hwlo L2808Hwhi

/-- **The packed terminal accepts `L2808`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2808Term : pCheckTerm L2808W L2808Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2808TermPos : ∀ x ∈ L2808Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2808Ctx) L2808W_le L2808W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2808Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2808Shape pshapes_len)
    L2808Shape hpos hfoldPS L2808Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2808Bank {x : Fin 6 → ℝ} (hx : x ∈ L2808Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2808TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2809 -/

def L2809Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2809Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2809Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2809Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2809Cert : NLICert6 := mkRad2Cert L2809Lo L2809Hi L2809Cq L2809Wq

def L2809W : Fin 6 → PInt := rad2W L2809Cert

theorem L2809W_le : ∀ i, (L2809Cert.wq i).toQ ≤ (L2809W i).toQ := rad2W_le _

theorem L2809W_nonneg : ∀ i, 0 ≤ (L2809Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2809Wq i).toQ := by fin_cases i <;> norm_num [L2809Wq, QR.toQ]
  exact h

theorem L2809Shape : L2809Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2809Hlo : ∀ i, ((L2809Lo i).toQ : ℝ) ≤ ((L2809Cq i).toQ : ℝ) := by
  intro i
  have h : (L2809Lo i).toQ ≤ (L2809Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2809Hhi : ∀ i, ((L2809Cq i).toQ : ℝ) ≤ ((L2809Hi i).toQ : ℝ) := by
  intro i
  have h : (L2809Cq i).toQ ≤ (L2809Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2809Hwlo : ∀ i, ((L2809Cq i).toQ : ℝ) - ((L2809Lo i).toQ : ℝ) ≤ ((L2809Wq i).toQ : ℝ) := by
  intro i
  have h : (L2809Cq i).toQ - (L2809Lo i).toQ ≤ (L2809Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2809Hwhi : ∀ i, ((L2809Hi i).toQ : ℝ) - ((L2809Cq i).toQ : ℝ) ≤ ((L2809Wq i).toQ : ℝ) := by
  intro i
  have h : (L2809Hi i).toQ - (L2809Cq i).toQ ≤ (L2809Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2809Ctx : NLCtx L2809Cert :=
  mkCtx L2809Cert L2809Hlo L2809Hhi L2809Hwlo L2809Hwhi

/-- **The packed terminal accepts `L2809`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2809Term : pCheckTerm L2809W L2809Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2809TermPos : ∀ x ∈ L2809Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2809Ctx) L2809W_le L2809W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2809Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2809Shape pshapes_len)
    L2809Shape hpos hfoldPS L2809Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2809Bank {x : Fin 6 → ℝ} (hx : x ∈ L2809Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2809TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2810 -/

def L2810Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2810Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2810Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2810Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2810Cert : NLICert6 := mkRad2Cert L2810Lo L2810Hi L2810Cq L2810Wq

def L2810W : Fin 6 → PInt := rad2W L2810Cert

theorem L2810W_le : ∀ i, (L2810Cert.wq i).toQ ≤ (L2810W i).toQ := rad2W_le _

theorem L2810W_nonneg : ∀ i, 0 ≤ (L2810Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2810Wq i).toQ := by fin_cases i <;> norm_num [L2810Wq, QR.toQ]
  exact h

theorem L2810Shape : L2810Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2810Hlo : ∀ i, ((L2810Lo i).toQ : ℝ) ≤ ((L2810Cq i).toQ : ℝ) := by
  intro i
  have h : (L2810Lo i).toQ ≤ (L2810Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2810Hhi : ∀ i, ((L2810Cq i).toQ : ℝ) ≤ ((L2810Hi i).toQ : ℝ) := by
  intro i
  have h : (L2810Cq i).toQ ≤ (L2810Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2810Hwlo : ∀ i, ((L2810Cq i).toQ : ℝ) - ((L2810Lo i).toQ : ℝ) ≤ ((L2810Wq i).toQ : ℝ) := by
  intro i
  have h : (L2810Cq i).toQ - (L2810Lo i).toQ ≤ (L2810Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2810Hwhi : ∀ i, ((L2810Hi i).toQ : ℝ) - ((L2810Cq i).toQ : ℝ) ≤ ((L2810Wq i).toQ : ℝ) := by
  intro i
  have h : (L2810Hi i).toQ - (L2810Cq i).toQ ≤ (L2810Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2810Ctx : NLCtx L2810Cert :=
  mkCtx L2810Cert L2810Hlo L2810Hhi L2810Hwlo L2810Hwhi

/-- **The packed terminal accepts `L2810`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2810Term : pCheckTerm L2810W L2810Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2810TermPos : ∀ x ∈ L2810Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2810Ctx) L2810W_le L2810W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2810Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2810Shape pshapes_len)
    L2810Shape hpos hfoldPS L2810Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2810Bank {x : Fin 6 → ℝ} (hx : x ∈ L2810Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2810TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2811 -/

def L2811Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2811Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2811Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2811Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2811Cert : NLICert6 := mkRad2Cert L2811Lo L2811Hi L2811Cq L2811Wq

def L2811W : Fin 6 → PInt := rad2W L2811Cert

theorem L2811W_le : ∀ i, (L2811Cert.wq i).toQ ≤ (L2811W i).toQ := rad2W_le _

theorem L2811W_nonneg : ∀ i, 0 ≤ (L2811Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2811Wq i).toQ := by fin_cases i <;> norm_num [L2811Wq, QR.toQ]
  exact h

theorem L2811Shape : L2811Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2811Hlo : ∀ i, ((L2811Lo i).toQ : ℝ) ≤ ((L2811Cq i).toQ : ℝ) := by
  intro i
  have h : (L2811Lo i).toQ ≤ (L2811Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2811Hhi : ∀ i, ((L2811Cq i).toQ : ℝ) ≤ ((L2811Hi i).toQ : ℝ) := by
  intro i
  have h : (L2811Cq i).toQ ≤ (L2811Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2811Hwlo : ∀ i, ((L2811Cq i).toQ : ℝ) - ((L2811Lo i).toQ : ℝ) ≤ ((L2811Wq i).toQ : ℝ) := by
  intro i
  have h : (L2811Cq i).toQ - (L2811Lo i).toQ ≤ (L2811Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2811Hwhi : ∀ i, ((L2811Hi i).toQ : ℝ) - ((L2811Cq i).toQ : ℝ) ≤ ((L2811Wq i).toQ : ℝ) := by
  intro i
  have h : (L2811Hi i).toQ - (L2811Cq i).toQ ≤ (L2811Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2811Ctx : NLCtx L2811Cert :=
  mkCtx L2811Cert L2811Hlo L2811Hhi L2811Hwlo L2811Hwhi

/-- **The packed terminal accepts `L2811`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2811Term : pCheckTerm L2811W L2811Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2811TermPos : ∀ x ∈ L2811Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2811Ctx) L2811W_le L2811W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2811Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2811Shape pshapes_len)
    L2811Shape hpos hfoldPS L2811Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2811Bank {x : Fin 6 → ℝ} (hx : x ∈ L2811Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2811TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2812 -/

def L2812Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2812Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2812Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2812Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2812Cert : NLICert6 := mkRad2Cert L2812Lo L2812Hi L2812Cq L2812Wq

def L2812W : Fin 6 → PInt := rad2W L2812Cert

theorem L2812W_le : ∀ i, (L2812Cert.wq i).toQ ≤ (L2812W i).toQ := rad2W_le _

theorem L2812W_nonneg : ∀ i, 0 ≤ (L2812Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2812Wq i).toQ := by fin_cases i <;> norm_num [L2812Wq, QR.toQ]
  exact h

theorem L2812Shape : L2812Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2812Hlo : ∀ i, ((L2812Lo i).toQ : ℝ) ≤ ((L2812Cq i).toQ : ℝ) := by
  intro i
  have h : (L2812Lo i).toQ ≤ (L2812Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2812Hhi : ∀ i, ((L2812Cq i).toQ : ℝ) ≤ ((L2812Hi i).toQ : ℝ) := by
  intro i
  have h : (L2812Cq i).toQ ≤ (L2812Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2812Hwlo : ∀ i, ((L2812Cq i).toQ : ℝ) - ((L2812Lo i).toQ : ℝ) ≤ ((L2812Wq i).toQ : ℝ) := by
  intro i
  have h : (L2812Cq i).toQ - (L2812Lo i).toQ ≤ (L2812Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2812Hwhi : ∀ i, ((L2812Hi i).toQ : ℝ) - ((L2812Cq i).toQ : ℝ) ≤ ((L2812Wq i).toQ : ℝ) := by
  intro i
  have h : (L2812Hi i).toQ - (L2812Cq i).toQ ≤ (L2812Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2812Ctx : NLCtx L2812Cert :=
  mkCtx L2812Cert L2812Hlo L2812Hhi L2812Hwlo L2812Hwhi

/-- **The packed terminal accepts `L2812`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2812Term : pCheckTerm L2812W L2812Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2812TermPos : ∀ x ∈ L2812Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2812Ctx) L2812W_le L2812W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2812Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2812Shape pshapes_len)
    L2812Shape hpos hfoldPS L2812Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2812Bank {x : Fin 6 → ℝ} (hx : x ∈ L2812Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2812TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2813 -/

def L2813Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2813Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2813Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2813Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2813Cert : NLICert6 := mkRad2Cert L2813Lo L2813Hi L2813Cq L2813Wq

def L2813W : Fin 6 → PInt := rad2W L2813Cert

theorem L2813W_le : ∀ i, (L2813Cert.wq i).toQ ≤ (L2813W i).toQ := rad2W_le _

theorem L2813W_nonneg : ∀ i, 0 ≤ (L2813Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2813Wq i).toQ := by fin_cases i <;> norm_num [L2813Wq, QR.toQ]
  exact h

theorem L2813Shape : L2813Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2813Hlo : ∀ i, ((L2813Lo i).toQ : ℝ) ≤ ((L2813Cq i).toQ : ℝ) := by
  intro i
  have h : (L2813Lo i).toQ ≤ (L2813Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2813Hhi : ∀ i, ((L2813Cq i).toQ : ℝ) ≤ ((L2813Hi i).toQ : ℝ) := by
  intro i
  have h : (L2813Cq i).toQ ≤ (L2813Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2813Hwlo : ∀ i, ((L2813Cq i).toQ : ℝ) - ((L2813Lo i).toQ : ℝ) ≤ ((L2813Wq i).toQ : ℝ) := by
  intro i
  have h : (L2813Cq i).toQ - (L2813Lo i).toQ ≤ (L2813Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2813Hwhi : ∀ i, ((L2813Hi i).toQ : ℝ) - ((L2813Cq i).toQ : ℝ) ≤ ((L2813Wq i).toQ : ℝ) := by
  intro i
  have h : (L2813Hi i).toQ - (L2813Cq i).toQ ≤ (L2813Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2813Ctx : NLCtx L2813Cert :=
  mkCtx L2813Cert L2813Hlo L2813Hhi L2813Hwlo L2813Hwhi

/-- **The packed terminal accepts `L2813`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2813Term : pCheckTerm L2813W L2813Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2813TermPos : ∀ x ∈ L2813Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2813Ctx) L2813W_le L2813W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2813Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2813Shape pshapes_len)
    L2813Shape hpos hfoldPS L2813Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2813Bank {x : Fin 6 → ℝ} (hx : x ∈ L2813Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2813TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2814 -/

def L2814Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2814Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2814Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2814Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2814Cert : NLICert6 := mkRad2Cert L2814Lo L2814Hi L2814Cq L2814Wq

def L2814W : Fin 6 → PInt := rad2W L2814Cert

theorem L2814W_le : ∀ i, (L2814Cert.wq i).toQ ≤ (L2814W i).toQ := rad2W_le _

theorem L2814W_nonneg : ∀ i, 0 ≤ (L2814Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2814Wq i).toQ := by fin_cases i <;> norm_num [L2814Wq, QR.toQ]
  exact h

theorem L2814Shape : L2814Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2814Hlo : ∀ i, ((L2814Lo i).toQ : ℝ) ≤ ((L2814Cq i).toQ : ℝ) := by
  intro i
  have h : (L2814Lo i).toQ ≤ (L2814Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2814Hhi : ∀ i, ((L2814Cq i).toQ : ℝ) ≤ ((L2814Hi i).toQ : ℝ) := by
  intro i
  have h : (L2814Cq i).toQ ≤ (L2814Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2814Hwlo : ∀ i, ((L2814Cq i).toQ : ℝ) - ((L2814Lo i).toQ : ℝ) ≤ ((L2814Wq i).toQ : ℝ) := by
  intro i
  have h : (L2814Cq i).toQ - (L2814Lo i).toQ ≤ (L2814Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2814Hwhi : ∀ i, ((L2814Hi i).toQ : ℝ) - ((L2814Cq i).toQ : ℝ) ≤ ((L2814Wq i).toQ : ℝ) := by
  intro i
  have h : (L2814Hi i).toQ - (L2814Cq i).toQ ≤ (L2814Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2814Ctx : NLCtx L2814Cert :=
  mkCtx L2814Cert L2814Hlo L2814Hhi L2814Hwlo L2814Hwhi

/-- **The packed terminal accepts `L2814`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2814Term : pCheckTerm L2814W L2814Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2814TermPos : ∀ x ∈ L2814Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2814Ctx) L2814W_le L2814W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2814Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2814Shape pshapes_len)
    L2814Shape hpos hfoldPS L2814Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2814Bank {x : Fin 6 → ℝ} (hx : x ∈ L2814Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2814TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2815 -/

def L2815Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2815Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2815Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2815Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2815Cert : NLICert6 := mkRad2Cert L2815Lo L2815Hi L2815Cq L2815Wq

def L2815W : Fin 6 → PInt := rad2W L2815Cert

theorem L2815W_le : ∀ i, (L2815Cert.wq i).toQ ≤ (L2815W i).toQ := rad2W_le _

theorem L2815W_nonneg : ∀ i, 0 ≤ (L2815Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2815Wq i).toQ := by fin_cases i <;> norm_num [L2815Wq, QR.toQ]
  exact h

theorem L2815Shape : L2815Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2815Hlo : ∀ i, ((L2815Lo i).toQ : ℝ) ≤ ((L2815Cq i).toQ : ℝ) := by
  intro i
  have h : (L2815Lo i).toQ ≤ (L2815Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2815Hhi : ∀ i, ((L2815Cq i).toQ : ℝ) ≤ ((L2815Hi i).toQ : ℝ) := by
  intro i
  have h : (L2815Cq i).toQ ≤ (L2815Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2815Hwlo : ∀ i, ((L2815Cq i).toQ : ℝ) - ((L2815Lo i).toQ : ℝ) ≤ ((L2815Wq i).toQ : ℝ) := by
  intro i
  have h : (L2815Cq i).toQ - (L2815Lo i).toQ ≤ (L2815Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2815Hwhi : ∀ i, ((L2815Hi i).toQ : ℝ) - ((L2815Cq i).toQ : ℝ) ≤ ((L2815Wq i).toQ : ℝ) := by
  intro i
  have h : (L2815Hi i).toQ - (L2815Cq i).toQ ≤ (L2815Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2815Ctx : NLCtx L2815Cert :=
  mkCtx L2815Cert L2815Hlo L2815Hhi L2815Hwlo L2815Hwhi

/-- **The packed terminal accepts `L2815`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2815Term : pCheckTerm L2815W L2815Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2815TermPos : ∀ x ∈ L2815Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2815Ctx) L2815W_le L2815W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2815Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2815Shape pshapes_len)
    L2815Shape hpos hfoldPS L2815Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2815Bank {x : Fin 6 → ℝ} (hx : x ∈ L2815Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2815TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
