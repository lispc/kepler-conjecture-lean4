/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_021 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0336 -/

def L0336Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(208691 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0336Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0336Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(420279 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0336Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0336Cert : NLICert6 := mkRad2Cert L0336Lo L0336Hi L0336Cq L0336Wq

def L0336W : Fin 6 → PInt := rad2W L0336Cert

theorem L0336W_le : ∀ i, (L0336Cert.wq i).toQ ≤ (L0336W i).toQ := rad2W_le _

theorem L0336W_nonneg : ∀ i, 0 ≤ (L0336Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0336Wq i).toQ := by fin_cases i <;> norm_num [L0336Wq, QR.toQ]
  exact h

theorem L0336Shape : L0336Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0336Hlo : ∀ i, ((L0336Lo i).toQ : ℝ) ≤ ((L0336Cq i).toQ : ℝ) := by
  intro i
  have h : (L0336Lo i).toQ ≤ (L0336Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0336Hhi : ∀ i, ((L0336Cq i).toQ : ℝ) ≤ ((L0336Hi i).toQ : ℝ) := by
  intro i
  have h : (L0336Cq i).toQ ≤ (L0336Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0336Hwlo : ∀ i, ((L0336Cq i).toQ : ℝ) - ((L0336Lo i).toQ : ℝ) ≤ ((L0336Wq i).toQ : ℝ) := by
  intro i
  have h : (L0336Cq i).toQ - (L0336Lo i).toQ ≤ (L0336Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0336Hwhi : ∀ i, ((L0336Hi i).toQ : ℝ) - ((L0336Cq i).toQ : ℝ) ≤ ((L0336Wq i).toQ : ℝ) := by
  intro i
  have h : (L0336Hi i).toQ - (L0336Cq i).toQ ≤ (L0336Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0336Ctx : NLCtx L0336Cert :=
  mkCtx L0336Cert L0336Hlo L0336Hhi L0336Hwlo L0336Hwhi

/-- **The packed terminal accepts `L0336`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0336Term : pCheckTerm L0336W L0336Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0336TermPos : ∀ x ∈ L0336Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0336Ctx) L0336W_le L0336W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0336Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0336Shape pshapes_len)
    L0336Shape hpos hfoldPS L0336Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0336Bank {x : Fin 6 → ℝ} (hx : x ∈ L0336Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0336TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0337 -/

def L0337Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0337Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0337Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0337Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0337Cert : NLICert6 := mkRad2Cert L0337Lo L0337Hi L0337Cq L0337Wq

def L0337W : Fin 6 → PInt := rad2W L0337Cert

theorem L0337W_le : ∀ i, (L0337Cert.wq i).toQ ≤ (L0337W i).toQ := rad2W_le _

theorem L0337W_nonneg : ∀ i, 0 ≤ (L0337Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0337Wq i).toQ := by fin_cases i <;> norm_num [L0337Wq, QR.toQ]
  exact h

theorem L0337Shape : L0337Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0337Hlo : ∀ i, ((L0337Lo i).toQ : ℝ) ≤ ((L0337Cq i).toQ : ℝ) := by
  intro i
  have h : (L0337Lo i).toQ ≤ (L0337Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0337Hhi : ∀ i, ((L0337Cq i).toQ : ℝ) ≤ ((L0337Hi i).toQ : ℝ) := by
  intro i
  have h : (L0337Cq i).toQ ≤ (L0337Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0337Hwlo : ∀ i, ((L0337Cq i).toQ : ℝ) - ((L0337Lo i).toQ : ℝ) ≤ ((L0337Wq i).toQ : ℝ) := by
  intro i
  have h : (L0337Cq i).toQ - (L0337Lo i).toQ ≤ (L0337Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0337Hwhi : ∀ i, ((L0337Hi i).toQ : ℝ) - ((L0337Cq i).toQ : ℝ) ≤ ((L0337Wq i).toQ : ℝ) := by
  intro i
  have h : (L0337Hi i).toQ - (L0337Cq i).toQ ≤ (L0337Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0337Ctx : NLCtx L0337Cert :=
  mkCtx L0337Cert L0337Hlo L0337Hhi L0337Hwlo L0337Hwhi

/-- **The packed terminal accepts `L0337`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0337Term : pCheckTerm L0337W L0337Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0337TermPos : ∀ x ∈ L0337Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0337Ctx) L0337W_le L0337W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0337Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0337Shape pshapes_len)
    L0337Shape hpos hfoldPS L0337Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0337Bank {x : Fin 6 → ℝ} (hx : x ∈ L0337Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0337TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0338 -/

def L0338Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0338Hi : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0338Cq : Fin 6 → QR := ![⟨(411017 : Int), 159999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0338Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0338Cert : NLICert6 := mkRad2Cert L0338Lo L0338Hi L0338Cq L0338Wq

def L0338W : Fin 6 → PInt := rad2W L0338Cert

theorem L0338W_le : ∀ i, (L0338Cert.wq i).toQ ≤ (L0338W i).toQ := rad2W_le _

theorem L0338W_nonneg : ∀ i, 0 ≤ (L0338Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0338Wq i).toQ := by fin_cases i <;> norm_num [L0338Wq, QR.toQ]
  exact h

theorem L0338Shape : L0338Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0338Hlo : ∀ i, ((L0338Lo i).toQ : ℝ) ≤ ((L0338Cq i).toQ : ℝ) := by
  intro i
  have h : (L0338Lo i).toQ ≤ (L0338Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0338Hhi : ∀ i, ((L0338Cq i).toQ : ℝ) ≤ ((L0338Hi i).toQ : ℝ) := by
  intro i
  have h : (L0338Cq i).toQ ≤ (L0338Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0338Hwlo : ∀ i, ((L0338Cq i).toQ : ℝ) - ((L0338Lo i).toQ : ℝ) ≤ ((L0338Wq i).toQ : ℝ) := by
  intro i
  have h : (L0338Cq i).toQ - (L0338Lo i).toQ ≤ (L0338Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0338Hwhi : ∀ i, ((L0338Hi i).toQ : ℝ) - ((L0338Cq i).toQ : ℝ) ≤ ((L0338Wq i).toQ : ℝ) := by
  intro i
  have h : (L0338Hi i).toQ - (L0338Cq i).toQ ≤ (L0338Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0338Ctx : NLCtx L0338Cert :=
  mkCtx L0338Cert L0338Hlo L0338Hhi L0338Hwlo L0338Hwhi

/-- **The packed terminal accepts `L0338`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0338Term : pCheckTerm L0338W L0338Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0338TermPos : ∀ x ∈ L0338Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0338Ctx) L0338W_le L0338W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0338Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0338Shape pshapes_len)
    L0338Shape hpos hfoldPS L0338Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0338Bank {x : Fin 6 → ℝ} (hx : x ∈ L0338Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0338TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0339 -/

def L0339Lo : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0339Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0339Cq : Fin 6 → QR := ![⟨(414763 : Int), 159999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0339Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0339Cert : NLICert6 := mkRad2Cert L0339Lo L0339Hi L0339Cq L0339Wq

def L0339W : Fin 6 → PInt := rad2W L0339Cert

theorem L0339W_le : ∀ i, (L0339Cert.wq i).toQ ≤ (L0339W i).toQ := rad2W_le _

theorem L0339W_nonneg : ∀ i, 0 ≤ (L0339Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0339Wq i).toQ := by fin_cases i <;> norm_num [L0339Wq, QR.toQ]
  exact h

theorem L0339Shape : L0339Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0339Hlo : ∀ i, ((L0339Lo i).toQ : ℝ) ≤ ((L0339Cq i).toQ : ℝ) := by
  intro i
  have h : (L0339Lo i).toQ ≤ (L0339Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0339Hhi : ∀ i, ((L0339Cq i).toQ : ℝ) ≤ ((L0339Hi i).toQ : ℝ) := by
  intro i
  have h : (L0339Cq i).toQ ≤ (L0339Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0339Hwlo : ∀ i, ((L0339Cq i).toQ : ℝ) - ((L0339Lo i).toQ : ℝ) ≤ ((L0339Wq i).toQ : ℝ) := by
  intro i
  have h : (L0339Cq i).toQ - (L0339Lo i).toQ ≤ (L0339Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0339Hwhi : ∀ i, ((L0339Hi i).toQ : ℝ) - ((L0339Cq i).toQ : ℝ) ≤ ((L0339Wq i).toQ : ℝ) := by
  intro i
  have h : (L0339Hi i).toQ - (L0339Cq i).toQ ≤ (L0339Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0339Ctx : NLCtx L0339Cert :=
  mkCtx L0339Cert L0339Hlo L0339Hhi L0339Hwlo L0339Hwhi

/-- **The packed terminal accepts `L0339`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0339Term : pCheckTerm L0339W L0339Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0339TermPos : ∀ x ∈ L0339Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0339Ctx) L0339W_le L0339W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0339Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0339Shape pshapes_len)
    L0339Shape hpos hfoldPS L0339Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0339Bank {x : Fin 6 → ℝ} (hx : x ∈ L0339Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0339TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0340 -/

def L0340Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0340Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0340Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0340Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0340Cert : NLICert6 := mkRad2Cert L0340Lo L0340Hi L0340Cq L0340Wq

def L0340W : Fin 6 → PInt := rad2W L0340Cert

theorem L0340W_le : ∀ i, (L0340Cert.wq i).toQ ≤ (L0340W i).toQ := rad2W_le _

theorem L0340W_nonneg : ∀ i, 0 ≤ (L0340Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0340Wq i).toQ := by fin_cases i <;> norm_num [L0340Wq, QR.toQ]
  exact h

theorem L0340Shape : L0340Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0340Hlo : ∀ i, ((L0340Lo i).toQ : ℝ) ≤ ((L0340Cq i).toQ : ℝ) := by
  intro i
  have h : (L0340Lo i).toQ ≤ (L0340Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0340Hhi : ∀ i, ((L0340Cq i).toQ : ℝ) ≤ ((L0340Hi i).toQ : ℝ) := by
  intro i
  have h : (L0340Cq i).toQ ≤ (L0340Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0340Hwlo : ∀ i, ((L0340Cq i).toQ : ℝ) - ((L0340Lo i).toQ : ℝ) ≤ ((L0340Wq i).toQ : ℝ) := by
  intro i
  have h : (L0340Cq i).toQ - (L0340Lo i).toQ ≤ (L0340Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0340Hwhi : ∀ i, ((L0340Hi i).toQ : ℝ) - ((L0340Cq i).toQ : ℝ) ≤ ((L0340Wq i).toQ : ℝ) := by
  intro i
  have h : (L0340Hi i).toQ - (L0340Cq i).toQ ≤ (L0340Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0340Ctx : NLCtx L0340Cert :=
  mkCtx L0340Cert L0340Hlo L0340Hhi L0340Hwlo L0340Hwhi

/-- **The packed terminal accepts `L0340`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0340Term : pCheckTerm L0340W L0340Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0340TermPos : ∀ x ∈ L0340Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0340Ctx) L0340W_le L0340W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0340Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0340Shape pshapes_len)
    L0340Shape hpos hfoldPS L0340Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0340Bank {x : Fin 6 → ℝ} (hx : x ∈ L0340Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0340TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0341 -/

def L0341Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0341Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0341Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0341Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0341Cert : NLICert6 := mkRad2Cert L0341Lo L0341Hi L0341Cq L0341Wq

def L0341W : Fin 6 → PInt := rad2W L0341Cert

theorem L0341W_le : ∀ i, (L0341Cert.wq i).toQ ≤ (L0341W i).toQ := rad2W_le _

theorem L0341W_nonneg : ∀ i, 0 ≤ (L0341Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0341Wq i).toQ := by fin_cases i <;> norm_num [L0341Wq, QR.toQ]
  exact h

theorem L0341Shape : L0341Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0341Hlo : ∀ i, ((L0341Lo i).toQ : ℝ) ≤ ((L0341Cq i).toQ : ℝ) := by
  intro i
  have h : (L0341Lo i).toQ ≤ (L0341Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0341Hhi : ∀ i, ((L0341Cq i).toQ : ℝ) ≤ ((L0341Hi i).toQ : ℝ) := by
  intro i
  have h : (L0341Cq i).toQ ≤ (L0341Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0341Hwlo : ∀ i, ((L0341Cq i).toQ : ℝ) - ((L0341Lo i).toQ : ℝ) ≤ ((L0341Wq i).toQ : ℝ) := by
  intro i
  have h : (L0341Cq i).toQ - (L0341Lo i).toQ ≤ (L0341Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0341Hwhi : ∀ i, ((L0341Hi i).toQ : ℝ) - ((L0341Cq i).toQ : ℝ) ≤ ((L0341Wq i).toQ : ℝ) := by
  intro i
  have h : (L0341Hi i).toQ - (L0341Cq i).toQ ≤ (L0341Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0341Ctx : NLCtx L0341Cert :=
  mkCtx L0341Cert L0341Hlo L0341Hhi L0341Hwlo L0341Hwhi

/-- **The packed terminal accepts `L0341`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0341Term : pCheckTerm L0341W L0341Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0341TermPos : ∀ x ∈ L0341Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0341Ctx) L0341W_le L0341W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0341Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0341Shape pshapes_len)
    L0341Shape hpos hfoldPS L0341Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0341Bank {x : Fin 6 → ℝ} (hx : x ∈ L0341Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0341TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0342 -/

def L0342Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0342Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0342Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0342Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0342Cert : NLICert6 := mkRad2Cert L0342Lo L0342Hi L0342Cq L0342Wq

def L0342W : Fin 6 → PInt := rad2W L0342Cert

theorem L0342W_le : ∀ i, (L0342Cert.wq i).toQ ≤ (L0342W i).toQ := rad2W_le _

theorem L0342W_nonneg : ∀ i, 0 ≤ (L0342Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0342Wq i).toQ := by fin_cases i <;> norm_num [L0342Wq, QR.toQ]
  exact h

theorem L0342Shape : L0342Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0342Hlo : ∀ i, ((L0342Lo i).toQ : ℝ) ≤ ((L0342Cq i).toQ : ℝ) := by
  intro i
  have h : (L0342Lo i).toQ ≤ (L0342Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0342Hhi : ∀ i, ((L0342Cq i).toQ : ℝ) ≤ ((L0342Hi i).toQ : ℝ) := by
  intro i
  have h : (L0342Cq i).toQ ≤ (L0342Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0342Hwlo : ∀ i, ((L0342Cq i).toQ : ℝ) - ((L0342Lo i).toQ : ℝ) ≤ ((L0342Wq i).toQ : ℝ) := by
  intro i
  have h : (L0342Cq i).toQ - (L0342Lo i).toQ ≤ (L0342Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0342Hwhi : ∀ i, ((L0342Hi i).toQ : ℝ) - ((L0342Cq i).toQ : ℝ) ≤ ((L0342Wq i).toQ : ℝ) := by
  intro i
  have h : (L0342Hi i).toQ - (L0342Cq i).toQ ≤ (L0342Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0342Ctx : NLCtx L0342Cert :=
  mkCtx L0342Cert L0342Hlo L0342Hhi L0342Hwlo L0342Hwhi

/-- **The packed terminal accepts `L0342`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0342Term : pCheckTerm L0342W L0342Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0342TermPos : ∀ x ∈ L0342Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0342Ctx) L0342W_le L0342W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0342Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0342Shape pshapes_len)
    L0342Shape hpos hfoldPS L0342Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0342Bank {x : Fin 6 → ℝ} (hx : x ∈ L0342Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0342TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0343 -/

def L0343Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0343Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0343Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(402897 : Int), 199999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0343Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0343Cert : NLICert6 := mkRad2Cert L0343Lo L0343Hi L0343Cq L0343Wq

def L0343W : Fin 6 → PInt := rad2W L0343Cert

theorem L0343W_le : ∀ i, (L0343Cert.wq i).toQ ≤ (L0343W i).toQ := rad2W_le _

theorem L0343W_nonneg : ∀ i, 0 ≤ (L0343Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0343Wq i).toQ := by fin_cases i <;> norm_num [L0343Wq, QR.toQ]
  exact h

theorem L0343Shape : L0343Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0343Hlo : ∀ i, ((L0343Lo i).toQ : ℝ) ≤ ((L0343Cq i).toQ : ℝ) := by
  intro i
  have h : (L0343Lo i).toQ ≤ (L0343Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0343Hhi : ∀ i, ((L0343Cq i).toQ : ℝ) ≤ ((L0343Hi i).toQ : ℝ) := by
  intro i
  have h : (L0343Cq i).toQ ≤ (L0343Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0343Hwlo : ∀ i, ((L0343Cq i).toQ : ℝ) - ((L0343Lo i).toQ : ℝ) ≤ ((L0343Wq i).toQ : ℝ) := by
  intro i
  have h : (L0343Cq i).toQ - (L0343Lo i).toQ ≤ (L0343Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0343Hwhi : ∀ i, ((L0343Hi i).toQ : ℝ) - ((L0343Cq i).toQ : ℝ) ≤ ((L0343Wq i).toQ : ℝ) := by
  intro i
  have h : (L0343Hi i).toQ - (L0343Cq i).toQ ≤ (L0343Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0343Ctx : NLCtx L0343Cert :=
  mkCtx L0343Cert L0343Hlo L0343Hhi L0343Hwlo L0343Hwhi

/-- **The packed terminal accepts `L0343`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0343Term : pCheckTerm L0343W L0343Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0343TermPos : ∀ x ∈ L0343Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0343Ctx) L0343W_le L0343W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0343Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0343Shape pshapes_len)
    L0343Shape hpos hfoldPS L0343Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0343Bank {x : Fin 6 → ℝ} (hx : x ∈ L0343Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0343TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0344 -/

def L0344Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0344Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0344Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(408691 : Int), 199999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0344Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0344Cert : NLICert6 := mkRad2Cert L0344Lo L0344Hi L0344Cq L0344Wq

def L0344W : Fin 6 → PInt := rad2W L0344Cert

theorem L0344W_le : ∀ i, (L0344Cert.wq i).toQ ≤ (L0344W i).toQ := rad2W_le _

theorem L0344W_nonneg : ∀ i, 0 ≤ (L0344Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0344Wq i).toQ := by fin_cases i <;> norm_num [L0344Wq, QR.toQ]
  exact h

theorem L0344Shape : L0344Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0344Hlo : ∀ i, ((L0344Lo i).toQ : ℝ) ≤ ((L0344Cq i).toQ : ℝ) := by
  intro i
  have h : (L0344Lo i).toQ ≤ (L0344Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0344Hhi : ∀ i, ((L0344Cq i).toQ : ℝ) ≤ ((L0344Hi i).toQ : ℝ) := by
  intro i
  have h : (L0344Cq i).toQ ≤ (L0344Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0344Hwlo : ∀ i, ((L0344Cq i).toQ : ℝ) - ((L0344Lo i).toQ : ℝ) ≤ ((L0344Wq i).toQ : ℝ) := by
  intro i
  have h : (L0344Cq i).toQ - (L0344Lo i).toQ ≤ (L0344Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0344Hwhi : ∀ i, ((L0344Hi i).toQ : ℝ) - ((L0344Cq i).toQ : ℝ) ≤ ((L0344Wq i).toQ : ℝ) := by
  intro i
  have h : (L0344Hi i).toQ - (L0344Cq i).toQ ≤ (L0344Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0344Ctx : NLCtx L0344Cert :=
  mkCtx L0344Cert L0344Hlo L0344Hhi L0344Hwlo L0344Hwhi

/-- **The packed terminal accepts `L0344`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0344Term : pCheckTerm L0344W L0344Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0344TermPos : ∀ x ∈ L0344Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0344Ctx) L0344W_le L0344W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0344Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0344Shape pshapes_len)
    L0344Shape hpos hfoldPS L0344Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0344Bank {x : Fin 6 → ℝ} (hx : x ∈ L0344Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0344TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0345 -/

def L0345Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0345Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0345Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0345Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0345Cert : NLICert6 := mkRad2Cert L0345Lo L0345Hi L0345Cq L0345Wq

def L0345W : Fin 6 → PInt := rad2W L0345Cert

theorem L0345W_le : ∀ i, (L0345Cert.wq i).toQ ≤ (L0345W i).toQ := rad2W_le _

theorem L0345W_nonneg : ∀ i, 0 ≤ (L0345Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0345Wq i).toQ := by fin_cases i <;> norm_num [L0345Wq, QR.toQ]
  exact h

theorem L0345Shape : L0345Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0345Hlo : ∀ i, ((L0345Lo i).toQ : ℝ) ≤ ((L0345Cq i).toQ : ℝ) := by
  intro i
  have h : (L0345Lo i).toQ ≤ (L0345Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0345Hhi : ∀ i, ((L0345Cq i).toQ : ℝ) ≤ ((L0345Hi i).toQ : ℝ) := by
  intro i
  have h : (L0345Cq i).toQ ≤ (L0345Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0345Hwlo : ∀ i, ((L0345Cq i).toQ : ℝ) - ((L0345Lo i).toQ : ℝ) ≤ ((L0345Wq i).toQ : ℝ) := by
  intro i
  have h : (L0345Cq i).toQ - (L0345Lo i).toQ ≤ (L0345Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0345Hwhi : ∀ i, ((L0345Hi i).toQ : ℝ) - ((L0345Cq i).toQ : ℝ) ≤ ((L0345Wq i).toQ : ℝ) := by
  intro i
  have h : (L0345Hi i).toQ - (L0345Cq i).toQ ≤ (L0345Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0345Ctx : NLCtx L0345Cert :=
  mkCtx L0345Cert L0345Hlo L0345Hhi L0345Hwlo L0345Hwhi

/-- **The packed terminal accepts `L0345`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0345Term : pCheckTerm L0345W L0345Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0345TermPos : ∀ x ∈ L0345Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0345Ctx) L0345W_le L0345W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0345Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0345Shape pshapes_len)
    L0345Shape hpos hfoldPS L0345Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0345Bank {x : Fin 6 → ℝ} (hx : x ∈ L0345Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0345TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0346 -/

def L0346Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0346Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0346Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0346Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0346Cert : NLICert6 := mkRad2Cert L0346Lo L0346Hi L0346Cq L0346Wq

def L0346W : Fin 6 → PInt := rad2W L0346Cert

theorem L0346W_le : ∀ i, (L0346Cert.wq i).toQ ≤ (L0346W i).toQ := rad2W_le _

theorem L0346W_nonneg : ∀ i, 0 ≤ (L0346Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0346Wq i).toQ := by fin_cases i <;> norm_num [L0346Wq, QR.toQ]
  exact h

theorem L0346Shape : L0346Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0346Hlo : ∀ i, ((L0346Lo i).toQ : ℝ) ≤ ((L0346Cq i).toQ : ℝ) := by
  intro i
  have h : (L0346Lo i).toQ ≤ (L0346Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0346Hhi : ∀ i, ((L0346Cq i).toQ : ℝ) ≤ ((L0346Hi i).toQ : ℝ) := by
  intro i
  have h : (L0346Cq i).toQ ≤ (L0346Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0346Hwlo : ∀ i, ((L0346Cq i).toQ : ℝ) - ((L0346Lo i).toQ : ℝ) ≤ ((L0346Wq i).toQ : ℝ) := by
  intro i
  have h : (L0346Cq i).toQ - (L0346Lo i).toQ ≤ (L0346Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0346Hwhi : ∀ i, ((L0346Hi i).toQ : ℝ) - ((L0346Cq i).toQ : ℝ) ≤ ((L0346Wq i).toQ : ℝ) := by
  intro i
  have h : (L0346Hi i).toQ - (L0346Cq i).toQ ≤ (L0346Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0346Ctx : NLCtx L0346Cert :=
  mkCtx L0346Cert L0346Hlo L0346Hhi L0346Hwlo L0346Hwhi

/-- **The packed terminal accepts `L0346`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0346Term : pCheckTerm L0346W L0346Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0346TermPos : ∀ x ∈ L0346Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0346Ctx) L0346W_le L0346W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0346Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0346Shape pshapes_len)
    L0346Shape hpos hfoldPS L0346Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0346Bank {x : Fin 6 → ℝ} (hx : x ∈ L0346Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0346TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0347 -/

def L0347Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0347Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0347Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0347Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0347Cert : NLICert6 := mkRad2Cert L0347Lo L0347Hi L0347Cq L0347Wq

def L0347W : Fin 6 → PInt := rad2W L0347Cert

theorem L0347W_le : ∀ i, (L0347Cert.wq i).toQ ≤ (L0347W i).toQ := rad2W_le _

theorem L0347W_nonneg : ∀ i, 0 ≤ (L0347Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0347Wq i).toQ := by fin_cases i <;> norm_num [L0347Wq, QR.toQ]
  exact h

theorem L0347Shape : L0347Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0347Hlo : ∀ i, ((L0347Lo i).toQ : ℝ) ≤ ((L0347Cq i).toQ : ℝ) := by
  intro i
  have h : (L0347Lo i).toQ ≤ (L0347Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0347Hhi : ∀ i, ((L0347Cq i).toQ : ℝ) ≤ ((L0347Hi i).toQ : ℝ) := by
  intro i
  have h : (L0347Cq i).toQ ≤ (L0347Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0347Hwlo : ∀ i, ((L0347Cq i).toQ : ℝ) - ((L0347Lo i).toQ : ℝ) ≤ ((L0347Wq i).toQ : ℝ) := by
  intro i
  have h : (L0347Cq i).toQ - (L0347Lo i).toQ ≤ (L0347Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0347Hwhi : ∀ i, ((L0347Hi i).toQ : ℝ) - ((L0347Cq i).toQ : ℝ) ≤ ((L0347Wq i).toQ : ℝ) := by
  intro i
  have h : (L0347Hi i).toQ - (L0347Cq i).toQ ≤ (L0347Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0347Ctx : NLCtx L0347Cert :=
  mkCtx L0347Cert L0347Hlo L0347Hhi L0347Hwlo L0347Hwhi

/-- **The packed terminal accepts `L0347`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0347Term : pCheckTerm L0347W L0347Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0347TermPos : ∀ x ∈ L0347Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0347Ctx) L0347W_le L0347W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0347Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0347Shape pshapes_len)
    L0347Shape hpos hfoldPS L0347Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0347Bank {x : Fin 6 → ℝ} (hx : x ∈ L0347Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0347TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0348 -/

def L0348Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0348Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0348Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0348Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0348Cert : NLICert6 := mkRad2Cert L0348Lo L0348Hi L0348Cq L0348Wq

def L0348W : Fin 6 → PInt := rad2W L0348Cert

theorem L0348W_le : ∀ i, (L0348Cert.wq i).toQ ≤ (L0348W i).toQ := rad2W_le _

theorem L0348W_nonneg : ∀ i, 0 ≤ (L0348Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0348Wq i).toQ := by fin_cases i <;> norm_num [L0348Wq, QR.toQ]
  exact h

theorem L0348Shape : L0348Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0348Hlo : ∀ i, ((L0348Lo i).toQ : ℝ) ≤ ((L0348Cq i).toQ : ℝ) := by
  intro i
  have h : (L0348Lo i).toQ ≤ (L0348Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0348Hhi : ∀ i, ((L0348Cq i).toQ : ℝ) ≤ ((L0348Hi i).toQ : ℝ) := by
  intro i
  have h : (L0348Cq i).toQ ≤ (L0348Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0348Hwlo : ∀ i, ((L0348Cq i).toQ : ℝ) - ((L0348Lo i).toQ : ℝ) ≤ ((L0348Wq i).toQ : ℝ) := by
  intro i
  have h : (L0348Cq i).toQ - (L0348Lo i).toQ ≤ (L0348Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0348Hwhi : ∀ i, ((L0348Hi i).toQ : ℝ) - ((L0348Cq i).toQ : ℝ) ≤ ((L0348Wq i).toQ : ℝ) := by
  intro i
  have h : (L0348Hi i).toQ - (L0348Cq i).toQ ≤ (L0348Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0348Ctx : NLCtx L0348Cert :=
  mkCtx L0348Cert L0348Hlo L0348Hhi L0348Hwlo L0348Hwhi

/-- **The packed terminal accepts `L0348`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0348Term : pCheckTerm L0348W L0348Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0348TermPos : ∀ x ∈ L0348Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0348Ctx) L0348W_le L0348W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0348Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0348Shape pshapes_len)
    L0348Shape hpos hfoldPS L0348Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0348Bank {x : Fin 6 → ℝ} (hx : x ∈ L0348Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0348TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0349 -/

def L0349Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0349Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0349Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0349Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0349Cert : NLICert6 := mkRad2Cert L0349Lo L0349Hi L0349Cq L0349Wq

def L0349W : Fin 6 → PInt := rad2W L0349Cert

theorem L0349W_le : ∀ i, (L0349Cert.wq i).toQ ≤ (L0349W i).toQ := rad2W_le _

theorem L0349W_nonneg : ∀ i, 0 ≤ (L0349Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0349Wq i).toQ := by fin_cases i <;> norm_num [L0349Wq, QR.toQ]
  exact h

theorem L0349Shape : L0349Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0349Hlo : ∀ i, ((L0349Lo i).toQ : ℝ) ≤ ((L0349Cq i).toQ : ℝ) := by
  intro i
  have h : (L0349Lo i).toQ ≤ (L0349Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0349Hhi : ∀ i, ((L0349Cq i).toQ : ℝ) ≤ ((L0349Hi i).toQ : ℝ) := by
  intro i
  have h : (L0349Cq i).toQ ≤ (L0349Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0349Hwlo : ∀ i, ((L0349Cq i).toQ : ℝ) - ((L0349Lo i).toQ : ℝ) ≤ ((L0349Wq i).toQ : ℝ) := by
  intro i
  have h : (L0349Cq i).toQ - (L0349Lo i).toQ ≤ (L0349Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0349Hwhi : ∀ i, ((L0349Hi i).toQ : ℝ) - ((L0349Cq i).toQ : ℝ) ≤ ((L0349Wq i).toQ : ℝ) := by
  intro i
  have h : (L0349Hi i).toQ - (L0349Cq i).toQ ≤ (L0349Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0349Ctx : NLCtx L0349Cert :=
  mkCtx L0349Cert L0349Hlo L0349Hhi L0349Hwlo L0349Hwhi

/-- **The packed terminal accepts `L0349`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0349Term : pCheckTerm L0349W L0349Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0349TermPos : ∀ x ∈ L0349Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0349Ctx) L0349W_le L0349W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0349Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0349Shape pshapes_len)
    L0349Shape hpos hfoldPS L0349Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0349Bank {x : Fin 6 → ℝ} (hx : x ∈ L0349Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0349TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0350 -/

def L0350Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0350Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0350Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0350Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0350Cert : NLICert6 := mkRad2Cert L0350Lo L0350Hi L0350Cq L0350Wq

def L0350W : Fin 6 → PInt := rad2W L0350Cert

theorem L0350W_le : ∀ i, (L0350Cert.wq i).toQ ≤ (L0350W i).toQ := rad2W_le _

theorem L0350W_nonneg : ∀ i, 0 ≤ (L0350Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0350Wq i).toQ := by fin_cases i <;> norm_num [L0350Wq, QR.toQ]
  exact h

theorem L0350Shape : L0350Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0350Hlo : ∀ i, ((L0350Lo i).toQ : ℝ) ≤ ((L0350Cq i).toQ : ℝ) := by
  intro i
  have h : (L0350Lo i).toQ ≤ (L0350Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0350Hhi : ∀ i, ((L0350Cq i).toQ : ℝ) ≤ ((L0350Hi i).toQ : ℝ) := by
  intro i
  have h : (L0350Cq i).toQ ≤ (L0350Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0350Hwlo : ∀ i, ((L0350Cq i).toQ : ℝ) - ((L0350Lo i).toQ : ℝ) ≤ ((L0350Wq i).toQ : ℝ) := by
  intro i
  have h : (L0350Cq i).toQ - (L0350Lo i).toQ ≤ (L0350Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0350Hwhi : ∀ i, ((L0350Hi i).toQ : ℝ) - ((L0350Cq i).toQ : ℝ) ≤ ((L0350Wq i).toQ : ℝ) := by
  intro i
  have h : (L0350Hi i).toQ - (L0350Cq i).toQ ≤ (L0350Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0350Ctx : NLCtx L0350Cert :=
  mkCtx L0350Cert L0350Hlo L0350Hhi L0350Hwlo L0350Hwhi

/-- **The packed terminal accepts `L0350`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0350Term : pCheckTerm L0350W L0350Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0350TermPos : ∀ x ∈ L0350Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0350Ctx) L0350W_le L0350W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0350Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0350Shape pshapes_len)
    L0350Shape hpos hfoldPS L0350Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0350Bank {x : Fin 6 → ℝ} (hx : x ∈ L0350Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0350TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0351 -/

def L0351Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0351Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0351Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0351Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0351Cert : NLICert6 := mkRad2Cert L0351Lo L0351Hi L0351Cq L0351Wq

def L0351W : Fin 6 → PInt := rad2W L0351Cert

theorem L0351W_le : ∀ i, (L0351Cert.wq i).toQ ≤ (L0351W i).toQ := rad2W_le _

theorem L0351W_nonneg : ∀ i, 0 ≤ (L0351Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0351Wq i).toQ := by fin_cases i <;> norm_num [L0351Wq, QR.toQ]
  exact h

theorem L0351Shape : L0351Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0351Hlo : ∀ i, ((L0351Lo i).toQ : ℝ) ≤ ((L0351Cq i).toQ : ℝ) := by
  intro i
  have h : (L0351Lo i).toQ ≤ (L0351Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0351Hhi : ∀ i, ((L0351Cq i).toQ : ℝ) ≤ ((L0351Hi i).toQ : ℝ) := by
  intro i
  have h : (L0351Cq i).toQ ≤ (L0351Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0351Hwlo : ∀ i, ((L0351Cq i).toQ : ℝ) - ((L0351Lo i).toQ : ℝ) ≤ ((L0351Wq i).toQ : ℝ) := by
  intro i
  have h : (L0351Cq i).toQ - (L0351Lo i).toQ ≤ (L0351Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0351Hwhi : ∀ i, ((L0351Hi i).toQ : ℝ) - ((L0351Cq i).toQ : ℝ) ≤ ((L0351Wq i).toQ : ℝ) := by
  intro i
  have h : (L0351Hi i).toQ - (L0351Cq i).toQ ≤ (L0351Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0351Ctx : NLCtx L0351Cert :=
  mkCtx L0351Cert L0351Hlo L0351Hhi L0351Hwlo L0351Hwhi

/-- **The packed terminal accepts `L0351`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0351Term : pCheckTerm L0351W L0351Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0351TermPos : ∀ x ∈ L0351Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0351Ctx) L0351W_le L0351W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0351Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0351Shape pshapes_len)
    L0351Shape hpos hfoldPS L0351Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0351Bank {x : Fin 6 → ℝ} (hx : x ∈ L0351Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0351TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
