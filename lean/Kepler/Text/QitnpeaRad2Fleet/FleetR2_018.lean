/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_018 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0288 -/

def L0288Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0288Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0288Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0288Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0288Cert : NLICert6 := mkRad2Cert L0288Lo L0288Hi L0288Cq L0288Wq

def L0288W : Fin 6 → PInt := rad2W L0288Cert

theorem L0288W_le : ∀ i, (L0288Cert.wq i).toQ ≤ (L0288W i).toQ := rad2W_le _

theorem L0288W_nonneg : ∀ i, 0 ≤ (L0288Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0288Wq i).toQ := by fin_cases i <;> norm_num [L0288Wq, QR.toQ]
  exact h

theorem L0288Shape : L0288Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0288Hlo : ∀ i, ((L0288Lo i).toQ : ℝ) ≤ ((L0288Cq i).toQ : ℝ) := by
  intro i
  have h : (L0288Lo i).toQ ≤ (L0288Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0288Hhi : ∀ i, ((L0288Cq i).toQ : ℝ) ≤ ((L0288Hi i).toQ : ℝ) := by
  intro i
  have h : (L0288Cq i).toQ ≤ (L0288Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0288Hwlo : ∀ i, ((L0288Cq i).toQ : ℝ) - ((L0288Lo i).toQ : ℝ) ≤ ((L0288Wq i).toQ : ℝ) := by
  intro i
  have h : (L0288Cq i).toQ - (L0288Lo i).toQ ≤ (L0288Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0288Hwhi : ∀ i, ((L0288Hi i).toQ : ℝ) - ((L0288Cq i).toQ : ℝ) ≤ ((L0288Wq i).toQ : ℝ) := by
  intro i
  have h : (L0288Hi i).toQ - (L0288Cq i).toQ ≤ (L0288Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0288Ctx : NLCtx L0288Cert :=
  mkCtx L0288Cert L0288Hlo L0288Hhi L0288Hwlo L0288Hwhi

/-- **The packed terminal accepts `L0288`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0288Term : pCheckTerm L0288W L0288Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0288TermPos : ∀ x ∈ L0288Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0288Ctx) L0288W_le L0288W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0288Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0288Shape pshapes_len)
    L0288Shape hpos hfoldPS L0288Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0288Bank {x : Fin 6 → ℝ} (hx : x ∈ L0288Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0288TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0289 -/

def L0289Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0289Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0289Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0289Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0289Cert : NLICert6 := mkRad2Cert L0289Lo L0289Hi L0289Cq L0289Wq

def L0289W : Fin 6 → PInt := rad2W L0289Cert

theorem L0289W_le : ∀ i, (L0289Cert.wq i).toQ ≤ (L0289W i).toQ := rad2W_le _

theorem L0289W_nonneg : ∀ i, 0 ≤ (L0289Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0289Wq i).toQ := by fin_cases i <;> norm_num [L0289Wq, QR.toQ]
  exact h

theorem L0289Shape : L0289Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0289Hlo : ∀ i, ((L0289Lo i).toQ : ℝ) ≤ ((L0289Cq i).toQ : ℝ) := by
  intro i
  have h : (L0289Lo i).toQ ≤ (L0289Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0289Hhi : ∀ i, ((L0289Cq i).toQ : ℝ) ≤ ((L0289Hi i).toQ : ℝ) := by
  intro i
  have h : (L0289Cq i).toQ ≤ (L0289Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0289Hwlo : ∀ i, ((L0289Cq i).toQ : ℝ) - ((L0289Lo i).toQ : ℝ) ≤ ((L0289Wq i).toQ : ℝ) := by
  intro i
  have h : (L0289Cq i).toQ - (L0289Lo i).toQ ≤ (L0289Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0289Hwhi : ∀ i, ((L0289Hi i).toQ : ℝ) - ((L0289Cq i).toQ : ℝ) ≤ ((L0289Wq i).toQ : ℝ) := by
  intro i
  have h : (L0289Hi i).toQ - (L0289Cq i).toQ ≤ (L0289Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0289Ctx : NLCtx L0289Cert :=
  mkCtx L0289Cert L0289Hlo L0289Hhi L0289Hwlo L0289Hwhi

/-- **The packed terminal accepts `L0289`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0289Term : pCheckTerm L0289W L0289Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0289TermPos : ∀ x ∈ L0289Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0289Ctx) L0289W_le L0289W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0289Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0289Shape pshapes_len)
    L0289Shape hpos hfoldPS L0289Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0289Bank {x : Fin 6 → ℝ} (hx : x ∈ L0289Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0289TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0290 -/

def L0290Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0290Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0290Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0290Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0290Cert : NLICert6 := mkRad2Cert L0290Lo L0290Hi L0290Cq L0290Wq

def L0290W : Fin 6 → PInt := rad2W L0290Cert

theorem L0290W_le : ∀ i, (L0290Cert.wq i).toQ ≤ (L0290W i).toQ := rad2W_le _

theorem L0290W_nonneg : ∀ i, 0 ≤ (L0290Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0290Wq i).toQ := by fin_cases i <;> norm_num [L0290Wq, QR.toQ]
  exact h

theorem L0290Shape : L0290Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0290Hlo : ∀ i, ((L0290Lo i).toQ : ℝ) ≤ ((L0290Cq i).toQ : ℝ) := by
  intro i
  have h : (L0290Lo i).toQ ≤ (L0290Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0290Hhi : ∀ i, ((L0290Cq i).toQ : ℝ) ≤ ((L0290Hi i).toQ : ℝ) := by
  intro i
  have h : (L0290Cq i).toQ ≤ (L0290Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0290Hwlo : ∀ i, ((L0290Cq i).toQ : ℝ) - ((L0290Lo i).toQ : ℝ) ≤ ((L0290Wq i).toQ : ℝ) := by
  intro i
  have h : (L0290Cq i).toQ - (L0290Lo i).toQ ≤ (L0290Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0290Hwhi : ∀ i, ((L0290Hi i).toQ : ℝ) - ((L0290Cq i).toQ : ℝ) ≤ ((L0290Wq i).toQ : ℝ) := by
  intro i
  have h : (L0290Hi i).toQ - (L0290Cq i).toQ ≤ (L0290Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0290Ctx : NLCtx L0290Cert :=
  mkCtx L0290Cert L0290Hlo L0290Hhi L0290Hwlo L0290Hwhi

/-- **The packed terminal accepts `L0290`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0290Term : pCheckTerm L0290W L0290Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0290TermPos : ∀ x ∈ L0290Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0290Ctx) L0290W_le L0290W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0290Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0290Shape pshapes_len)
    L0290Shape hpos hfoldPS L0290Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0290Bank {x : Fin 6 → ℝ} (hx : x ∈ L0290Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0290TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0291 -/

def L0291Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0291Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0291Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0291Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0291Cert : NLICert6 := mkRad2Cert L0291Lo L0291Hi L0291Cq L0291Wq

def L0291W : Fin 6 → PInt := rad2W L0291Cert

theorem L0291W_le : ∀ i, (L0291Cert.wq i).toQ ≤ (L0291W i).toQ := rad2W_le _

theorem L0291W_nonneg : ∀ i, 0 ≤ (L0291Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0291Wq i).toQ := by fin_cases i <;> norm_num [L0291Wq, QR.toQ]
  exact h

theorem L0291Shape : L0291Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0291Hlo : ∀ i, ((L0291Lo i).toQ : ℝ) ≤ ((L0291Cq i).toQ : ℝ) := by
  intro i
  have h : (L0291Lo i).toQ ≤ (L0291Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0291Hhi : ∀ i, ((L0291Cq i).toQ : ℝ) ≤ ((L0291Hi i).toQ : ℝ) := by
  intro i
  have h : (L0291Cq i).toQ ≤ (L0291Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0291Hwlo : ∀ i, ((L0291Cq i).toQ : ℝ) - ((L0291Lo i).toQ : ℝ) ≤ ((L0291Wq i).toQ : ℝ) := by
  intro i
  have h : (L0291Cq i).toQ - (L0291Lo i).toQ ≤ (L0291Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0291Hwhi : ∀ i, ((L0291Hi i).toQ : ℝ) - ((L0291Cq i).toQ : ℝ) ≤ ((L0291Wq i).toQ : ℝ) := by
  intro i
  have h : (L0291Hi i).toQ - (L0291Cq i).toQ ≤ (L0291Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0291Ctx : NLCtx L0291Cert :=
  mkCtx L0291Cert L0291Hlo L0291Hhi L0291Hwlo L0291Hwhi

/-- **The packed terminal accepts `L0291`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0291Term : pCheckTerm L0291W L0291Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0291TermPos : ∀ x ∈ L0291Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0291Ctx) L0291W_le L0291W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0291Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0291Shape pshapes_len)
    L0291Shape hpos hfoldPS L0291Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0291Bank {x : Fin 6 → ℝ} (hx : x ∈ L0291Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0291TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0292 -/

def L0292Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0292Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0292Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0292Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0292Cert : NLICert6 := mkRad2Cert L0292Lo L0292Hi L0292Cq L0292Wq

def L0292W : Fin 6 → PInt := rad2W L0292Cert

theorem L0292W_le : ∀ i, (L0292Cert.wq i).toQ ≤ (L0292W i).toQ := rad2W_le _

theorem L0292W_nonneg : ∀ i, 0 ≤ (L0292Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0292Wq i).toQ := by fin_cases i <;> norm_num [L0292Wq, QR.toQ]
  exact h

theorem L0292Shape : L0292Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0292Hlo : ∀ i, ((L0292Lo i).toQ : ℝ) ≤ ((L0292Cq i).toQ : ℝ) := by
  intro i
  have h : (L0292Lo i).toQ ≤ (L0292Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0292Hhi : ∀ i, ((L0292Cq i).toQ : ℝ) ≤ ((L0292Hi i).toQ : ℝ) := by
  intro i
  have h : (L0292Cq i).toQ ≤ (L0292Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0292Hwlo : ∀ i, ((L0292Cq i).toQ : ℝ) - ((L0292Lo i).toQ : ℝ) ≤ ((L0292Wq i).toQ : ℝ) := by
  intro i
  have h : (L0292Cq i).toQ - (L0292Lo i).toQ ≤ (L0292Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0292Hwhi : ∀ i, ((L0292Hi i).toQ : ℝ) - ((L0292Cq i).toQ : ℝ) ≤ ((L0292Wq i).toQ : ℝ) := by
  intro i
  have h : (L0292Hi i).toQ - (L0292Cq i).toQ ≤ (L0292Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0292Ctx : NLCtx L0292Cert :=
  mkCtx L0292Cert L0292Hlo L0292Hhi L0292Hwlo L0292Hwhi

/-- **The packed terminal accepts `L0292`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0292Term : pCheckTerm L0292W L0292Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0292TermPos : ∀ x ∈ L0292Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0292Ctx) L0292W_le L0292W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0292Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0292Shape pshapes_len)
    L0292Shape hpos hfoldPS L0292Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0292Bank {x : Fin 6 → ℝ} (hx : x ∈ L0292Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0292TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0293 -/

def L0293Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0293Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0293Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0293Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0293Cert : NLICert6 := mkRad2Cert L0293Lo L0293Hi L0293Cq L0293Wq

def L0293W : Fin 6 → PInt := rad2W L0293Cert

theorem L0293W_le : ∀ i, (L0293Cert.wq i).toQ ≤ (L0293W i).toQ := rad2W_le _

theorem L0293W_nonneg : ∀ i, 0 ≤ (L0293Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0293Wq i).toQ := by fin_cases i <;> norm_num [L0293Wq, QR.toQ]
  exact h

theorem L0293Shape : L0293Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0293Hlo : ∀ i, ((L0293Lo i).toQ : ℝ) ≤ ((L0293Cq i).toQ : ℝ) := by
  intro i
  have h : (L0293Lo i).toQ ≤ (L0293Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0293Hhi : ∀ i, ((L0293Cq i).toQ : ℝ) ≤ ((L0293Hi i).toQ : ℝ) := by
  intro i
  have h : (L0293Cq i).toQ ≤ (L0293Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0293Hwlo : ∀ i, ((L0293Cq i).toQ : ℝ) - ((L0293Lo i).toQ : ℝ) ≤ ((L0293Wq i).toQ : ℝ) := by
  intro i
  have h : (L0293Cq i).toQ - (L0293Lo i).toQ ≤ (L0293Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0293Hwhi : ∀ i, ((L0293Hi i).toQ : ℝ) - ((L0293Cq i).toQ : ℝ) ≤ ((L0293Wq i).toQ : ℝ) := by
  intro i
  have h : (L0293Hi i).toQ - (L0293Cq i).toQ ≤ (L0293Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0293Ctx : NLCtx L0293Cert :=
  mkCtx L0293Cert L0293Hlo L0293Hhi L0293Hwlo L0293Hwhi

/-- **The packed terminal accepts `L0293`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0293Term : pCheckTerm L0293W L0293Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0293TermPos : ∀ x ∈ L0293Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0293Ctx) L0293W_le L0293W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0293Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0293Shape pshapes_len)
    L0293Shape hpos hfoldPS L0293Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0293Bank {x : Fin 6 → ℝ} (hx : x ∈ L0293Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0293TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0294 -/

def L0294Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0294Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0294Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0294Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0294Cert : NLICert6 := mkRad2Cert L0294Lo L0294Hi L0294Cq L0294Wq

def L0294W : Fin 6 → PInt := rad2W L0294Cert

theorem L0294W_le : ∀ i, (L0294Cert.wq i).toQ ≤ (L0294W i).toQ := rad2W_le _

theorem L0294W_nonneg : ∀ i, 0 ≤ (L0294Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0294Wq i).toQ := by fin_cases i <;> norm_num [L0294Wq, QR.toQ]
  exact h

theorem L0294Shape : L0294Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0294Hlo : ∀ i, ((L0294Lo i).toQ : ℝ) ≤ ((L0294Cq i).toQ : ℝ) := by
  intro i
  have h : (L0294Lo i).toQ ≤ (L0294Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0294Hhi : ∀ i, ((L0294Cq i).toQ : ℝ) ≤ ((L0294Hi i).toQ : ℝ) := by
  intro i
  have h : (L0294Cq i).toQ ≤ (L0294Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0294Hwlo : ∀ i, ((L0294Cq i).toQ : ℝ) - ((L0294Lo i).toQ : ℝ) ≤ ((L0294Wq i).toQ : ℝ) := by
  intro i
  have h : (L0294Cq i).toQ - (L0294Lo i).toQ ≤ (L0294Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0294Hwhi : ∀ i, ((L0294Hi i).toQ : ℝ) - ((L0294Cq i).toQ : ℝ) ≤ ((L0294Wq i).toQ : ℝ) := by
  intro i
  have h : (L0294Hi i).toQ - (L0294Cq i).toQ ≤ (L0294Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0294Ctx : NLCtx L0294Cert :=
  mkCtx L0294Cert L0294Hlo L0294Hhi L0294Hwlo L0294Hwhi

/-- **The packed terminal accepts `L0294`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0294Term : pCheckTerm L0294W L0294Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0294TermPos : ∀ x ∈ L0294Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0294Ctx) L0294W_le L0294W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0294Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0294Shape pshapes_len)
    L0294Shape hpos hfoldPS L0294Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0294Bank {x : Fin 6 → ℝ} (hx : x ∈ L0294Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0294TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0295 -/

def L0295Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0295Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0295Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0295Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0295Cert : NLICert6 := mkRad2Cert L0295Lo L0295Hi L0295Cq L0295Wq

def L0295W : Fin 6 → PInt := rad2W L0295Cert

theorem L0295W_le : ∀ i, (L0295Cert.wq i).toQ ≤ (L0295W i).toQ := rad2W_le _

theorem L0295W_nonneg : ∀ i, 0 ≤ (L0295Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0295Wq i).toQ := by fin_cases i <;> norm_num [L0295Wq, QR.toQ]
  exact h

theorem L0295Shape : L0295Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0295Hlo : ∀ i, ((L0295Lo i).toQ : ℝ) ≤ ((L0295Cq i).toQ : ℝ) := by
  intro i
  have h : (L0295Lo i).toQ ≤ (L0295Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0295Hhi : ∀ i, ((L0295Cq i).toQ : ℝ) ≤ ((L0295Hi i).toQ : ℝ) := by
  intro i
  have h : (L0295Cq i).toQ ≤ (L0295Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0295Hwlo : ∀ i, ((L0295Cq i).toQ : ℝ) - ((L0295Lo i).toQ : ℝ) ≤ ((L0295Wq i).toQ : ℝ) := by
  intro i
  have h : (L0295Cq i).toQ - (L0295Lo i).toQ ≤ (L0295Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0295Hwhi : ∀ i, ((L0295Hi i).toQ : ℝ) - ((L0295Cq i).toQ : ℝ) ≤ ((L0295Wq i).toQ : ℝ) := by
  intro i
  have h : (L0295Hi i).toQ - (L0295Cq i).toQ ≤ (L0295Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0295Ctx : NLCtx L0295Cert :=
  mkCtx L0295Cert L0295Hlo L0295Hhi L0295Hwlo L0295Hwhi

/-- **The packed terminal accepts `L0295`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0295Term : pCheckTerm L0295W L0295Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0295TermPos : ∀ x ∈ L0295Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0295Ctx) L0295W_le L0295W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0295Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0295Shape pshapes_len)
    L0295Shape hpos hfoldPS L0295Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0295Bank {x : Fin 6 → ℝ} (hx : x ∈ L0295Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0295TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0296 -/

def L0296Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0296Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0296Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0296Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0296Cert : NLICert6 := mkRad2Cert L0296Lo L0296Hi L0296Cq L0296Wq

def L0296W : Fin 6 → PInt := rad2W L0296Cert

theorem L0296W_le : ∀ i, (L0296Cert.wq i).toQ ≤ (L0296W i).toQ := rad2W_le _

theorem L0296W_nonneg : ∀ i, 0 ≤ (L0296Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0296Wq i).toQ := by fin_cases i <;> norm_num [L0296Wq, QR.toQ]
  exact h

theorem L0296Shape : L0296Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0296Hlo : ∀ i, ((L0296Lo i).toQ : ℝ) ≤ ((L0296Cq i).toQ : ℝ) := by
  intro i
  have h : (L0296Lo i).toQ ≤ (L0296Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0296Hhi : ∀ i, ((L0296Cq i).toQ : ℝ) ≤ ((L0296Hi i).toQ : ℝ) := by
  intro i
  have h : (L0296Cq i).toQ ≤ (L0296Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0296Hwlo : ∀ i, ((L0296Cq i).toQ : ℝ) - ((L0296Lo i).toQ : ℝ) ≤ ((L0296Wq i).toQ : ℝ) := by
  intro i
  have h : (L0296Cq i).toQ - (L0296Lo i).toQ ≤ (L0296Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0296Hwhi : ∀ i, ((L0296Hi i).toQ : ℝ) - ((L0296Cq i).toQ : ℝ) ≤ ((L0296Wq i).toQ : ℝ) := by
  intro i
  have h : (L0296Hi i).toQ - (L0296Cq i).toQ ≤ (L0296Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0296Ctx : NLCtx L0296Cert :=
  mkCtx L0296Cert L0296Hlo L0296Hhi L0296Hwlo L0296Hwhi

/-- **The packed terminal accepts `L0296`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0296Term : pCheckTerm L0296W L0296Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0296TermPos : ∀ x ∈ L0296Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0296Ctx) L0296W_le L0296W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0296Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0296Shape pshapes_len)
    L0296Shape hpos hfoldPS L0296Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0296Bank {x : Fin 6 → ℝ} (hx : x ∈ L0296Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0296TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0297 -/

def L0297Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0297Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0297Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0297Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0297Cert : NLICert6 := mkRad2Cert L0297Lo L0297Hi L0297Cq L0297Wq

def L0297W : Fin 6 → PInt := rad2W L0297Cert

theorem L0297W_le : ∀ i, (L0297Cert.wq i).toQ ≤ (L0297W i).toQ := rad2W_le _

theorem L0297W_nonneg : ∀ i, 0 ≤ (L0297Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0297Wq i).toQ := by fin_cases i <;> norm_num [L0297Wq, QR.toQ]
  exact h

theorem L0297Shape : L0297Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0297Hlo : ∀ i, ((L0297Lo i).toQ : ℝ) ≤ ((L0297Cq i).toQ : ℝ) := by
  intro i
  have h : (L0297Lo i).toQ ≤ (L0297Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0297Hhi : ∀ i, ((L0297Cq i).toQ : ℝ) ≤ ((L0297Hi i).toQ : ℝ) := by
  intro i
  have h : (L0297Cq i).toQ ≤ (L0297Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0297Hwlo : ∀ i, ((L0297Cq i).toQ : ℝ) - ((L0297Lo i).toQ : ℝ) ≤ ((L0297Wq i).toQ : ℝ) := by
  intro i
  have h : (L0297Cq i).toQ - (L0297Lo i).toQ ≤ (L0297Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0297Hwhi : ∀ i, ((L0297Hi i).toQ : ℝ) - ((L0297Cq i).toQ : ℝ) ≤ ((L0297Wq i).toQ : ℝ) := by
  intro i
  have h : (L0297Hi i).toQ - (L0297Cq i).toQ ≤ (L0297Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0297Ctx : NLCtx L0297Cert :=
  mkCtx L0297Cert L0297Hlo L0297Hhi L0297Hwlo L0297Hwhi

/-- **The packed terminal accepts `L0297`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0297Term : pCheckTerm L0297W L0297Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0297TermPos : ∀ x ∈ L0297Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0297Ctx) L0297W_le L0297W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0297Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0297Shape pshapes_len)
    L0297Shape hpos hfoldPS L0297Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0297Bank {x : Fin 6 → ℝ} (hx : x ∈ L0297Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0297TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0298 -/

def L0298Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0298Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0298Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0298Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0298Cert : NLICert6 := mkRad2Cert L0298Lo L0298Hi L0298Cq L0298Wq

def L0298W : Fin 6 → PInt := rad2W L0298Cert

theorem L0298W_le : ∀ i, (L0298Cert.wq i).toQ ≤ (L0298W i).toQ := rad2W_le _

theorem L0298W_nonneg : ∀ i, 0 ≤ (L0298Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0298Wq i).toQ := by fin_cases i <;> norm_num [L0298Wq, QR.toQ]
  exact h

theorem L0298Shape : L0298Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0298Hlo : ∀ i, ((L0298Lo i).toQ : ℝ) ≤ ((L0298Cq i).toQ : ℝ) := by
  intro i
  have h : (L0298Lo i).toQ ≤ (L0298Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0298Hhi : ∀ i, ((L0298Cq i).toQ : ℝ) ≤ ((L0298Hi i).toQ : ℝ) := by
  intro i
  have h : (L0298Cq i).toQ ≤ (L0298Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0298Hwlo : ∀ i, ((L0298Cq i).toQ : ℝ) - ((L0298Lo i).toQ : ℝ) ≤ ((L0298Wq i).toQ : ℝ) := by
  intro i
  have h : (L0298Cq i).toQ - (L0298Lo i).toQ ≤ (L0298Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0298Hwhi : ∀ i, ((L0298Hi i).toQ : ℝ) - ((L0298Cq i).toQ : ℝ) ≤ ((L0298Wq i).toQ : ℝ) := by
  intro i
  have h : (L0298Hi i).toQ - (L0298Cq i).toQ ≤ (L0298Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0298Ctx : NLCtx L0298Cert :=
  mkCtx L0298Cert L0298Hlo L0298Hhi L0298Hwlo L0298Hwhi

/-- **The packed terminal accepts `L0298`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0298Term : pCheckTerm L0298W L0298Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0298TermPos : ∀ x ∈ L0298Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0298Ctx) L0298W_le L0298W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0298Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0298Shape pshapes_len)
    L0298Shape hpos hfoldPS L0298Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0298Bank {x : Fin 6 → ℝ} (hx : x ∈ L0298Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0298TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0299 -/

def L0299Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0299Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0299Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(5412617 : Int), 1999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0299Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 9999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0299Cert : NLICert6 := mkRad2Cert L0299Lo L0299Hi L0299Cq L0299Wq

def L0299W : Fin 6 → PInt := rad2W L0299Cert

theorem L0299W_le : ∀ i, (L0299Cert.wq i).toQ ≤ (L0299W i).toQ := rad2W_le _

theorem L0299W_nonneg : ∀ i, 0 ≤ (L0299Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0299Wq i).toQ := by fin_cases i <;> norm_num [L0299Wq, QR.toQ]
  exact h

theorem L0299Shape : L0299Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0299Hlo : ∀ i, ((L0299Lo i).toQ : ℝ) ≤ ((L0299Cq i).toQ : ℝ) := by
  intro i
  have h : (L0299Lo i).toQ ≤ (L0299Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0299Hhi : ∀ i, ((L0299Cq i).toQ : ℝ) ≤ ((L0299Hi i).toQ : ℝ) := by
  intro i
  have h : (L0299Cq i).toQ ≤ (L0299Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0299Hwlo : ∀ i, ((L0299Cq i).toQ : ℝ) - ((L0299Lo i).toQ : ℝ) ≤ ((L0299Wq i).toQ : ℝ) := by
  intro i
  have h : (L0299Cq i).toQ - (L0299Lo i).toQ ≤ (L0299Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0299Hwhi : ∀ i, ((L0299Hi i).toQ : ℝ) - ((L0299Cq i).toQ : ℝ) ≤ ((L0299Wq i).toQ : ℝ) := by
  intro i
  have h : (L0299Hi i).toQ - (L0299Cq i).toQ ≤ (L0299Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0299Ctx : NLCtx L0299Cert :=
  mkCtx L0299Cert L0299Hlo L0299Hhi L0299Hwlo L0299Hwhi

/-- **The packed terminal accepts `L0299`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0299Term : pCheckTerm L0299W L0299Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0299TermPos : ∀ x ∈ L0299Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0299Ctx) L0299W_le L0299W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0299Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0299Shape pshapes_len)
    L0299Shape hpos hfoldPS L0299Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0299Bank {x : Fin 6 → ℝ} (hx : x ∈ L0299Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0299TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0300 -/

def L0300Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0300Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0300Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(27285119 : Int), 9999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0300Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 9999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0300Cert : NLICert6 := mkRad2Cert L0300Lo L0300Hi L0300Cq L0300Wq

def L0300W : Fin 6 → PInt := rad2W L0300Cert

theorem L0300W_le : ∀ i, (L0300Cert.wq i).toQ ≤ (L0300W i).toQ := rad2W_le _

theorem L0300W_nonneg : ∀ i, 0 ≤ (L0300Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0300Wq i).toQ := by fin_cases i <;> norm_num [L0300Wq, QR.toQ]
  exact h

theorem L0300Shape : L0300Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0300Hlo : ∀ i, ((L0300Lo i).toQ : ℝ) ≤ ((L0300Cq i).toQ : ℝ) := by
  intro i
  have h : (L0300Lo i).toQ ≤ (L0300Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0300Hhi : ∀ i, ((L0300Cq i).toQ : ℝ) ≤ ((L0300Hi i).toQ : ℝ) := by
  intro i
  have h : (L0300Cq i).toQ ≤ (L0300Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0300Hwlo : ∀ i, ((L0300Cq i).toQ : ℝ) - ((L0300Lo i).toQ : ℝ) ≤ ((L0300Wq i).toQ : ℝ) := by
  intro i
  have h : (L0300Cq i).toQ - (L0300Lo i).toQ ≤ (L0300Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0300Hwhi : ∀ i, ((L0300Hi i).toQ : ℝ) - ((L0300Cq i).toQ : ℝ) ≤ ((L0300Wq i).toQ : ℝ) := by
  intro i
  have h : (L0300Hi i).toQ - (L0300Cq i).toQ ≤ (L0300Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0300Ctx : NLCtx L0300Cert :=
  mkCtx L0300Cert L0300Hlo L0300Hhi L0300Hwlo L0300Hwhi

/-- **The packed terminal accepts `L0300`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0300Term : pCheckTerm L0300W L0300Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0300TermPos : ∀ x ∈ L0300Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0300Ctx) L0300W_le L0300W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0300Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0300Shape pshapes_len)
    L0300Shape hpos hfoldPS L0300Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0300Bank {x : Fin 6 → ℝ} (hx : x ∈ L0300Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0300TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0301 -/

def L0301Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0301Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0301Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0301Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0301Cert : NLICert6 := mkRad2Cert L0301Lo L0301Hi L0301Cq L0301Wq

def L0301W : Fin 6 → PInt := rad2W L0301Cert

theorem L0301W_le : ∀ i, (L0301Cert.wq i).toQ ≤ (L0301W i).toQ := rad2W_le _

theorem L0301W_nonneg : ∀ i, 0 ≤ (L0301Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0301Wq i).toQ := by fin_cases i <;> norm_num [L0301Wq, QR.toQ]
  exact h

theorem L0301Shape : L0301Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0301Hlo : ∀ i, ((L0301Lo i).toQ : ℝ) ≤ ((L0301Cq i).toQ : ℝ) := by
  intro i
  have h : (L0301Lo i).toQ ≤ (L0301Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0301Hhi : ∀ i, ((L0301Cq i).toQ : ℝ) ≤ ((L0301Hi i).toQ : ℝ) := by
  intro i
  have h : (L0301Cq i).toQ ≤ (L0301Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0301Hwlo : ∀ i, ((L0301Cq i).toQ : ℝ) - ((L0301Lo i).toQ : ℝ) ≤ ((L0301Wq i).toQ : ℝ) := by
  intro i
  have h : (L0301Cq i).toQ - (L0301Lo i).toQ ≤ (L0301Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0301Hwhi : ∀ i, ((L0301Hi i).toQ : ℝ) - ((L0301Cq i).toQ : ℝ) ≤ ((L0301Wq i).toQ : ℝ) := by
  intro i
  have h : (L0301Hi i).toQ - (L0301Cq i).toQ ≤ (L0301Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0301Ctx : NLCtx L0301Cert :=
  mkCtx L0301Cert L0301Hlo L0301Hhi L0301Hwlo L0301Hwhi

/-- **The packed terminal accepts `L0301`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0301Term : pCheckTerm L0301W L0301Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0301TermPos : ∀ x ∈ L0301Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0301Ctx) L0301W_le L0301W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0301Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0301Shape pshapes_len)
    L0301Shape hpos hfoldPS L0301Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0301Bank {x : Fin 6 → ℝ} (hx : x ∈ L0301Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0301TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0302 -/

def L0302Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0302Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0302Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(5412617 : Int), 1999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0302Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 9999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0302Cert : NLICert6 := mkRad2Cert L0302Lo L0302Hi L0302Cq L0302Wq

def L0302W : Fin 6 → PInt := rad2W L0302Cert

theorem L0302W_le : ∀ i, (L0302Cert.wq i).toQ ≤ (L0302W i).toQ := rad2W_le _

theorem L0302W_nonneg : ∀ i, 0 ≤ (L0302Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0302Wq i).toQ := by fin_cases i <;> norm_num [L0302Wq, QR.toQ]
  exact h

theorem L0302Shape : L0302Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0302Hlo : ∀ i, ((L0302Lo i).toQ : ℝ) ≤ ((L0302Cq i).toQ : ℝ) := by
  intro i
  have h : (L0302Lo i).toQ ≤ (L0302Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0302Hhi : ∀ i, ((L0302Cq i).toQ : ℝ) ≤ ((L0302Hi i).toQ : ℝ) := by
  intro i
  have h : (L0302Cq i).toQ ≤ (L0302Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0302Hwlo : ∀ i, ((L0302Cq i).toQ : ℝ) - ((L0302Lo i).toQ : ℝ) ≤ ((L0302Wq i).toQ : ℝ) := by
  intro i
  have h : (L0302Cq i).toQ - (L0302Lo i).toQ ≤ (L0302Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0302Hwhi : ∀ i, ((L0302Hi i).toQ : ℝ) - ((L0302Cq i).toQ : ℝ) ≤ ((L0302Wq i).toQ : ℝ) := by
  intro i
  have h : (L0302Hi i).toQ - (L0302Cq i).toQ ≤ (L0302Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0302Ctx : NLCtx L0302Cert :=
  mkCtx L0302Cert L0302Hlo L0302Hhi L0302Hwlo L0302Hwhi

/-- **The packed terminal accepts `L0302`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0302Term : pCheckTerm L0302W L0302Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0302TermPos : ∀ x ∈ L0302Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0302Ctx) L0302W_le L0302W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0302Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0302Shape pshapes_len)
    L0302Shape hpos hfoldPS L0302Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0302Bank {x : Fin 6 → ℝ} (hx : x ∈ L0302Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0302TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0303 -/

def L0303Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0303Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0303Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(27285119 : Int), 9999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0303Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 9999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0303Cert : NLICert6 := mkRad2Cert L0303Lo L0303Hi L0303Cq L0303Wq

def L0303W : Fin 6 → PInt := rad2W L0303Cert

theorem L0303W_le : ∀ i, (L0303Cert.wq i).toQ ≤ (L0303W i).toQ := rad2W_le _

theorem L0303W_nonneg : ∀ i, 0 ≤ (L0303Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0303Wq i).toQ := by fin_cases i <;> norm_num [L0303Wq, QR.toQ]
  exact h

theorem L0303Shape : L0303Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0303Hlo : ∀ i, ((L0303Lo i).toQ : ℝ) ≤ ((L0303Cq i).toQ : ℝ) := by
  intro i
  have h : (L0303Lo i).toQ ≤ (L0303Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0303Hhi : ∀ i, ((L0303Cq i).toQ : ℝ) ≤ ((L0303Hi i).toQ : ℝ) := by
  intro i
  have h : (L0303Cq i).toQ ≤ (L0303Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0303Hwlo : ∀ i, ((L0303Cq i).toQ : ℝ) - ((L0303Lo i).toQ : ℝ) ≤ ((L0303Wq i).toQ : ℝ) := by
  intro i
  have h : (L0303Cq i).toQ - (L0303Lo i).toQ ≤ (L0303Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0303Hwhi : ∀ i, ((L0303Hi i).toQ : ℝ) - ((L0303Cq i).toQ : ℝ) ≤ ((L0303Wq i).toQ : ℝ) := by
  intro i
  have h : (L0303Hi i).toQ - (L0303Cq i).toQ ≤ (L0303Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0303Ctx : NLCtx L0303Cert :=
  mkCtx L0303Cert L0303Hlo L0303Hhi L0303Hwlo L0303Hwhi

/-- **The packed terminal accepts `L0303`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0303Term : pCheckTerm L0303W L0303Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0303TermPos : ∀ x ∈ L0303Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0303Ctx) L0303W_le L0303W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0303Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0303Shape pshapes_len)
    L0303Shape hpos hfoldPS L0303Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0303Bank {x : Fin 6 → ℝ} (hx : x ∈ L0303Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0303TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
