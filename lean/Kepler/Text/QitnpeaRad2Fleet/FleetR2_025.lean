/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_025 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0400 -/

def L0400Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0400Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0400Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0400Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0400Cert : NLICert6 := mkRad2Cert L0400Lo L0400Hi L0400Cq L0400Wq

def L0400W : Fin 6 → PInt := rad2W L0400Cert

theorem L0400W_le : ∀ i, (L0400Cert.wq i).toQ ≤ (L0400W i).toQ := rad2W_le _

theorem L0400W_nonneg : ∀ i, 0 ≤ (L0400Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0400Wq i).toQ := by fin_cases i <;> norm_num [L0400Wq, QR.toQ]
  exact h

theorem L0400Shape : L0400Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0400Hlo : ∀ i, ((L0400Lo i).toQ : ℝ) ≤ ((L0400Cq i).toQ : ℝ) := by
  intro i
  have h : (L0400Lo i).toQ ≤ (L0400Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0400Hhi : ∀ i, ((L0400Cq i).toQ : ℝ) ≤ ((L0400Hi i).toQ : ℝ) := by
  intro i
  have h : (L0400Cq i).toQ ≤ (L0400Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0400Hwlo : ∀ i, ((L0400Cq i).toQ : ℝ) - ((L0400Lo i).toQ : ℝ) ≤ ((L0400Wq i).toQ : ℝ) := by
  intro i
  have h : (L0400Cq i).toQ - (L0400Lo i).toQ ≤ (L0400Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0400Hwhi : ∀ i, ((L0400Hi i).toQ : ℝ) - ((L0400Cq i).toQ : ℝ) ≤ ((L0400Wq i).toQ : ℝ) := by
  intro i
  have h : (L0400Hi i).toQ - (L0400Cq i).toQ ≤ (L0400Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0400Ctx : NLCtx L0400Cert :=
  mkCtx L0400Cert L0400Hlo L0400Hhi L0400Hwlo L0400Hwhi

/-- **The packed terminal accepts `L0400`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0400Term : pCheckTerm L0400W L0400Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0400TermPos : ∀ x ∈ L0400Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0400Ctx) L0400W_le L0400W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0400Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0400Shape pshapes_len)
    L0400Shape hpos hfoldPS L0400Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0400Bank {x : Fin 6 → ℝ} (hx : x ∈ L0400Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0400TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0401 -/

def L0401Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0401Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0401Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0401Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0401Cert : NLICert6 := mkRad2Cert L0401Lo L0401Hi L0401Cq L0401Wq

def L0401W : Fin 6 → PInt := rad2W L0401Cert

theorem L0401W_le : ∀ i, (L0401Cert.wq i).toQ ≤ (L0401W i).toQ := rad2W_le _

theorem L0401W_nonneg : ∀ i, 0 ≤ (L0401Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0401Wq i).toQ := by fin_cases i <;> norm_num [L0401Wq, QR.toQ]
  exact h

theorem L0401Shape : L0401Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0401Hlo : ∀ i, ((L0401Lo i).toQ : ℝ) ≤ ((L0401Cq i).toQ : ℝ) := by
  intro i
  have h : (L0401Lo i).toQ ≤ (L0401Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0401Hhi : ∀ i, ((L0401Cq i).toQ : ℝ) ≤ ((L0401Hi i).toQ : ℝ) := by
  intro i
  have h : (L0401Cq i).toQ ≤ (L0401Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0401Hwlo : ∀ i, ((L0401Cq i).toQ : ℝ) - ((L0401Lo i).toQ : ℝ) ≤ ((L0401Wq i).toQ : ℝ) := by
  intro i
  have h : (L0401Cq i).toQ - (L0401Lo i).toQ ≤ (L0401Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0401Hwhi : ∀ i, ((L0401Hi i).toQ : ℝ) - ((L0401Cq i).toQ : ℝ) ≤ ((L0401Wq i).toQ : ℝ) := by
  intro i
  have h : (L0401Hi i).toQ - (L0401Cq i).toQ ≤ (L0401Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0401Ctx : NLCtx L0401Cert :=
  mkCtx L0401Cert L0401Hlo L0401Hhi L0401Hwlo L0401Hwhi

/-- **The packed terminal accepts `L0401`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0401Term : pCheckTerm L0401W L0401Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0401TermPos : ∀ x ∈ L0401Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0401Ctx) L0401W_le L0401W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0401Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0401Shape pshapes_len)
    L0401Shape hpos hfoldPS L0401Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0401Bank {x : Fin 6 → ℝ} (hx : x ∈ L0401Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0401TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0402 -/

def L0402Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0402Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0402Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0402Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0402Cert : NLICert6 := mkRad2Cert L0402Lo L0402Hi L0402Cq L0402Wq

def L0402W : Fin 6 → PInt := rad2W L0402Cert

theorem L0402W_le : ∀ i, (L0402Cert.wq i).toQ ≤ (L0402W i).toQ := rad2W_le _

theorem L0402W_nonneg : ∀ i, 0 ≤ (L0402Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0402Wq i).toQ := by fin_cases i <;> norm_num [L0402Wq, QR.toQ]
  exact h

theorem L0402Shape : L0402Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0402Hlo : ∀ i, ((L0402Lo i).toQ : ℝ) ≤ ((L0402Cq i).toQ : ℝ) := by
  intro i
  have h : (L0402Lo i).toQ ≤ (L0402Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0402Hhi : ∀ i, ((L0402Cq i).toQ : ℝ) ≤ ((L0402Hi i).toQ : ℝ) := by
  intro i
  have h : (L0402Cq i).toQ ≤ (L0402Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0402Hwlo : ∀ i, ((L0402Cq i).toQ : ℝ) - ((L0402Lo i).toQ : ℝ) ≤ ((L0402Wq i).toQ : ℝ) := by
  intro i
  have h : (L0402Cq i).toQ - (L0402Lo i).toQ ≤ (L0402Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0402Hwhi : ∀ i, ((L0402Hi i).toQ : ℝ) - ((L0402Cq i).toQ : ℝ) ≤ ((L0402Wq i).toQ : ℝ) := by
  intro i
  have h : (L0402Hi i).toQ - (L0402Cq i).toQ ≤ (L0402Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0402Ctx : NLCtx L0402Cert :=
  mkCtx L0402Cert L0402Hlo L0402Hhi L0402Hwlo L0402Hwhi

/-- **The packed terminal accepts `L0402`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0402Term : pCheckTerm L0402W L0402Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0402TermPos : ∀ x ∈ L0402Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0402Ctx) L0402W_le L0402W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0402Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0402Shape pshapes_len)
    L0402Shape hpos hfoldPS L0402Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0402Bank {x : Fin 6 → ℝ} (hx : x ∈ L0402Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0402TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0403 -/

def L0403Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0403Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0403Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0403Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0403Cert : NLICert6 := mkRad2Cert L0403Lo L0403Hi L0403Cq L0403Wq

def L0403W : Fin 6 → PInt := rad2W L0403Cert

theorem L0403W_le : ∀ i, (L0403Cert.wq i).toQ ≤ (L0403W i).toQ := rad2W_le _

theorem L0403W_nonneg : ∀ i, 0 ≤ (L0403Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0403Wq i).toQ := by fin_cases i <;> norm_num [L0403Wq, QR.toQ]
  exact h

theorem L0403Shape : L0403Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0403Hlo : ∀ i, ((L0403Lo i).toQ : ℝ) ≤ ((L0403Cq i).toQ : ℝ) := by
  intro i
  have h : (L0403Lo i).toQ ≤ (L0403Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0403Hhi : ∀ i, ((L0403Cq i).toQ : ℝ) ≤ ((L0403Hi i).toQ : ℝ) := by
  intro i
  have h : (L0403Cq i).toQ ≤ (L0403Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0403Hwlo : ∀ i, ((L0403Cq i).toQ : ℝ) - ((L0403Lo i).toQ : ℝ) ≤ ((L0403Wq i).toQ : ℝ) := by
  intro i
  have h : (L0403Cq i).toQ - (L0403Lo i).toQ ≤ (L0403Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0403Hwhi : ∀ i, ((L0403Hi i).toQ : ℝ) - ((L0403Cq i).toQ : ℝ) ≤ ((L0403Wq i).toQ : ℝ) := by
  intro i
  have h : (L0403Hi i).toQ - (L0403Cq i).toQ ≤ (L0403Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0403Ctx : NLCtx L0403Cert :=
  mkCtx L0403Cert L0403Hlo L0403Hhi L0403Hwlo L0403Hwhi

/-- **The packed terminal accepts `L0403`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0403Term : pCheckTerm L0403W L0403Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0403TermPos : ∀ x ∈ L0403Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0403Ctx) L0403W_le L0403W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0403Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0403Shape pshapes_len)
    L0403Shape hpos hfoldPS L0403Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0403Bank {x : Fin 6 → ℝ} (hx : x ∈ L0403Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0403TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0404 -/

def L0404Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0404Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0404Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0404Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0404Cert : NLICert6 := mkRad2Cert L0404Lo L0404Hi L0404Cq L0404Wq

def L0404W : Fin 6 → PInt := rad2W L0404Cert

theorem L0404W_le : ∀ i, (L0404Cert.wq i).toQ ≤ (L0404W i).toQ := rad2W_le _

theorem L0404W_nonneg : ∀ i, 0 ≤ (L0404Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0404Wq i).toQ := by fin_cases i <;> norm_num [L0404Wq, QR.toQ]
  exact h

theorem L0404Shape : L0404Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0404Hlo : ∀ i, ((L0404Lo i).toQ : ℝ) ≤ ((L0404Cq i).toQ : ℝ) := by
  intro i
  have h : (L0404Lo i).toQ ≤ (L0404Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0404Hhi : ∀ i, ((L0404Cq i).toQ : ℝ) ≤ ((L0404Hi i).toQ : ℝ) := by
  intro i
  have h : (L0404Cq i).toQ ≤ (L0404Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0404Hwlo : ∀ i, ((L0404Cq i).toQ : ℝ) - ((L0404Lo i).toQ : ℝ) ≤ ((L0404Wq i).toQ : ℝ) := by
  intro i
  have h : (L0404Cq i).toQ - (L0404Lo i).toQ ≤ (L0404Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0404Hwhi : ∀ i, ((L0404Hi i).toQ : ℝ) - ((L0404Cq i).toQ : ℝ) ≤ ((L0404Wq i).toQ : ℝ) := by
  intro i
  have h : (L0404Hi i).toQ - (L0404Cq i).toQ ≤ (L0404Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0404Ctx : NLCtx L0404Cert :=
  mkCtx L0404Cert L0404Hlo L0404Hhi L0404Hwlo L0404Hwhi

/-- **The packed terminal accepts `L0404`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0404Term : pCheckTerm L0404W L0404Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0404TermPos : ∀ x ∈ L0404Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0404Ctx) L0404W_le L0404W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0404Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0404Shape pshapes_len)
    L0404Shape hpos hfoldPS L0404Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0404Bank {x : Fin 6 → ℝ} (hx : x ∈ L0404Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0404TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0405 -/

def L0405Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0405Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0405Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0405Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0405Cert : NLICert6 := mkRad2Cert L0405Lo L0405Hi L0405Cq L0405Wq

def L0405W : Fin 6 → PInt := rad2W L0405Cert

theorem L0405W_le : ∀ i, (L0405Cert.wq i).toQ ≤ (L0405W i).toQ := rad2W_le _

theorem L0405W_nonneg : ∀ i, 0 ≤ (L0405Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0405Wq i).toQ := by fin_cases i <;> norm_num [L0405Wq, QR.toQ]
  exact h

theorem L0405Shape : L0405Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0405Hlo : ∀ i, ((L0405Lo i).toQ : ℝ) ≤ ((L0405Cq i).toQ : ℝ) := by
  intro i
  have h : (L0405Lo i).toQ ≤ (L0405Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0405Hhi : ∀ i, ((L0405Cq i).toQ : ℝ) ≤ ((L0405Hi i).toQ : ℝ) := by
  intro i
  have h : (L0405Cq i).toQ ≤ (L0405Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0405Hwlo : ∀ i, ((L0405Cq i).toQ : ℝ) - ((L0405Lo i).toQ : ℝ) ≤ ((L0405Wq i).toQ : ℝ) := by
  intro i
  have h : (L0405Cq i).toQ - (L0405Lo i).toQ ≤ (L0405Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0405Hwhi : ∀ i, ((L0405Hi i).toQ : ℝ) - ((L0405Cq i).toQ : ℝ) ≤ ((L0405Wq i).toQ : ℝ) := by
  intro i
  have h : (L0405Hi i).toQ - (L0405Cq i).toQ ≤ (L0405Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0405Ctx : NLCtx L0405Cert :=
  mkCtx L0405Cert L0405Hlo L0405Hhi L0405Hwlo L0405Hwhi

/-- **The packed terminal accepts `L0405`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0405Term : pCheckTerm L0405W L0405Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0405TermPos : ∀ x ∈ L0405Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0405Ctx) L0405W_le L0405W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0405Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0405Shape pshapes_len)
    L0405Shape hpos hfoldPS L0405Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0405Bank {x : Fin 6 → ℝ} (hx : x ∈ L0405Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0405TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0406 -/

def L0406Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0406Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0406Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0406Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0406Cert : NLICert6 := mkRad2Cert L0406Lo L0406Hi L0406Cq L0406Wq

def L0406W : Fin 6 → PInt := rad2W L0406Cert

theorem L0406W_le : ∀ i, (L0406Cert.wq i).toQ ≤ (L0406W i).toQ := rad2W_le _

theorem L0406W_nonneg : ∀ i, 0 ≤ (L0406Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0406Wq i).toQ := by fin_cases i <;> norm_num [L0406Wq, QR.toQ]
  exact h

theorem L0406Shape : L0406Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0406Hlo : ∀ i, ((L0406Lo i).toQ : ℝ) ≤ ((L0406Cq i).toQ : ℝ) := by
  intro i
  have h : (L0406Lo i).toQ ≤ (L0406Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0406Hhi : ∀ i, ((L0406Cq i).toQ : ℝ) ≤ ((L0406Hi i).toQ : ℝ) := by
  intro i
  have h : (L0406Cq i).toQ ≤ (L0406Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0406Hwlo : ∀ i, ((L0406Cq i).toQ : ℝ) - ((L0406Lo i).toQ : ℝ) ≤ ((L0406Wq i).toQ : ℝ) := by
  intro i
  have h : (L0406Cq i).toQ - (L0406Lo i).toQ ≤ (L0406Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0406Hwhi : ∀ i, ((L0406Hi i).toQ : ℝ) - ((L0406Cq i).toQ : ℝ) ≤ ((L0406Wq i).toQ : ℝ) := by
  intro i
  have h : (L0406Hi i).toQ - (L0406Cq i).toQ ≤ (L0406Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0406Ctx : NLCtx L0406Cert :=
  mkCtx L0406Cert L0406Hlo L0406Hhi L0406Hwlo L0406Hwhi

/-- **The packed terminal accepts `L0406`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0406Term : pCheckTerm L0406W L0406Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0406TermPos : ∀ x ∈ L0406Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0406Ctx) L0406W_le L0406W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0406Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0406Shape pshapes_len)
    L0406Shape hpos hfoldPS L0406Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0406Bank {x : Fin 6 → ℝ} (hx : x ∈ L0406Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0406TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0407 -/

def L0407Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0407Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0407Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0407Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0407Cert : NLICert6 := mkRad2Cert L0407Lo L0407Hi L0407Cq L0407Wq

def L0407W : Fin 6 → PInt := rad2W L0407Cert

theorem L0407W_le : ∀ i, (L0407Cert.wq i).toQ ≤ (L0407W i).toQ := rad2W_le _

theorem L0407W_nonneg : ∀ i, 0 ≤ (L0407Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0407Wq i).toQ := by fin_cases i <;> norm_num [L0407Wq, QR.toQ]
  exact h

theorem L0407Shape : L0407Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0407Hlo : ∀ i, ((L0407Lo i).toQ : ℝ) ≤ ((L0407Cq i).toQ : ℝ) := by
  intro i
  have h : (L0407Lo i).toQ ≤ (L0407Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0407Hhi : ∀ i, ((L0407Cq i).toQ : ℝ) ≤ ((L0407Hi i).toQ : ℝ) := by
  intro i
  have h : (L0407Cq i).toQ ≤ (L0407Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0407Hwlo : ∀ i, ((L0407Cq i).toQ : ℝ) - ((L0407Lo i).toQ : ℝ) ≤ ((L0407Wq i).toQ : ℝ) := by
  intro i
  have h : (L0407Cq i).toQ - (L0407Lo i).toQ ≤ (L0407Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0407Hwhi : ∀ i, ((L0407Hi i).toQ : ℝ) - ((L0407Cq i).toQ : ℝ) ≤ ((L0407Wq i).toQ : ℝ) := by
  intro i
  have h : (L0407Hi i).toQ - (L0407Cq i).toQ ≤ (L0407Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0407Ctx : NLCtx L0407Cert :=
  mkCtx L0407Cert L0407Hlo L0407Hhi L0407Hwlo L0407Hwhi

/-- **The packed terminal accepts `L0407`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0407Term : pCheckTerm L0407W L0407Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0407TermPos : ∀ x ∈ L0407Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0407Ctx) L0407W_le L0407W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0407Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0407Shape pshapes_len)
    L0407Shape hpos hfoldPS L0407Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0407Bank {x : Fin 6 → ℝ} (hx : x ∈ L0407Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0407TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0408 -/

def L0408Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0408Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0408Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0408Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0408Cert : NLICert6 := mkRad2Cert L0408Lo L0408Hi L0408Cq L0408Wq

def L0408W : Fin 6 → PInt := rad2W L0408Cert

theorem L0408W_le : ∀ i, (L0408Cert.wq i).toQ ≤ (L0408W i).toQ := rad2W_le _

theorem L0408W_nonneg : ∀ i, 0 ≤ (L0408Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0408Wq i).toQ := by fin_cases i <;> norm_num [L0408Wq, QR.toQ]
  exact h

theorem L0408Shape : L0408Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0408Hlo : ∀ i, ((L0408Lo i).toQ : ℝ) ≤ ((L0408Cq i).toQ : ℝ) := by
  intro i
  have h : (L0408Lo i).toQ ≤ (L0408Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0408Hhi : ∀ i, ((L0408Cq i).toQ : ℝ) ≤ ((L0408Hi i).toQ : ℝ) := by
  intro i
  have h : (L0408Cq i).toQ ≤ (L0408Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0408Hwlo : ∀ i, ((L0408Cq i).toQ : ℝ) - ((L0408Lo i).toQ : ℝ) ≤ ((L0408Wq i).toQ : ℝ) := by
  intro i
  have h : (L0408Cq i).toQ - (L0408Lo i).toQ ≤ (L0408Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0408Hwhi : ∀ i, ((L0408Hi i).toQ : ℝ) - ((L0408Cq i).toQ : ℝ) ≤ ((L0408Wq i).toQ : ℝ) := by
  intro i
  have h : (L0408Hi i).toQ - (L0408Cq i).toQ ≤ (L0408Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0408Ctx : NLCtx L0408Cert :=
  mkCtx L0408Cert L0408Hlo L0408Hhi L0408Hwlo L0408Hwhi

/-- **The packed terminal accepts `L0408`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0408Term : pCheckTerm L0408W L0408Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0408TermPos : ∀ x ∈ L0408Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0408Ctx) L0408W_le L0408W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0408Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0408Shape pshapes_len)
    L0408Shape hpos hfoldPS L0408Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0408Bank {x : Fin 6 → ℝ} (hx : x ∈ L0408Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0408TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0409 -/

def L0409Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0409Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0409Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0409Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0409Cert : NLICert6 := mkRad2Cert L0409Lo L0409Hi L0409Cq L0409Wq

def L0409W : Fin 6 → PInt := rad2W L0409Cert

theorem L0409W_le : ∀ i, (L0409Cert.wq i).toQ ≤ (L0409W i).toQ := rad2W_le _

theorem L0409W_nonneg : ∀ i, 0 ≤ (L0409Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0409Wq i).toQ := by fin_cases i <;> norm_num [L0409Wq, QR.toQ]
  exact h

theorem L0409Shape : L0409Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0409Hlo : ∀ i, ((L0409Lo i).toQ : ℝ) ≤ ((L0409Cq i).toQ : ℝ) := by
  intro i
  have h : (L0409Lo i).toQ ≤ (L0409Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0409Hhi : ∀ i, ((L0409Cq i).toQ : ℝ) ≤ ((L0409Hi i).toQ : ℝ) := by
  intro i
  have h : (L0409Cq i).toQ ≤ (L0409Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0409Hwlo : ∀ i, ((L0409Cq i).toQ : ℝ) - ((L0409Lo i).toQ : ℝ) ≤ ((L0409Wq i).toQ : ℝ) := by
  intro i
  have h : (L0409Cq i).toQ - (L0409Lo i).toQ ≤ (L0409Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0409Hwhi : ∀ i, ((L0409Hi i).toQ : ℝ) - ((L0409Cq i).toQ : ℝ) ≤ ((L0409Wq i).toQ : ℝ) := by
  intro i
  have h : (L0409Hi i).toQ - (L0409Cq i).toQ ≤ (L0409Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0409Ctx : NLCtx L0409Cert :=
  mkCtx L0409Cert L0409Hlo L0409Hhi L0409Hwlo L0409Hwhi

/-- **The packed terminal accepts `L0409`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0409Term : pCheckTerm L0409W L0409Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0409TermPos : ∀ x ∈ L0409Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0409Ctx) L0409W_le L0409W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0409Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0409Shape pshapes_len)
    L0409Shape hpos hfoldPS L0409Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0409Bank {x : Fin 6 → ℝ} (hx : x ∈ L0409Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0409TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0410 -/

def L0410Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0410Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(208691 : Int), 99999⟩]
def L0410Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0410Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0410Cert : NLICert6 := mkRad2Cert L0410Lo L0410Hi L0410Cq L0410Wq

def L0410W : Fin 6 → PInt := rad2W L0410Cert

theorem L0410W_le : ∀ i, (L0410Cert.wq i).toQ ≤ (L0410W i).toQ := rad2W_le _

theorem L0410W_nonneg : ∀ i, 0 ≤ (L0410Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0410Wq i).toQ := by fin_cases i <;> norm_num [L0410Wq, QR.toQ]
  exact h

theorem L0410Shape : L0410Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0410Hlo : ∀ i, ((L0410Lo i).toQ : ℝ) ≤ ((L0410Cq i).toQ : ℝ) := by
  intro i
  have h : (L0410Lo i).toQ ≤ (L0410Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0410Hhi : ∀ i, ((L0410Cq i).toQ : ℝ) ≤ ((L0410Hi i).toQ : ℝ) := by
  intro i
  have h : (L0410Cq i).toQ ≤ (L0410Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0410Hwlo : ∀ i, ((L0410Cq i).toQ : ℝ) - ((L0410Lo i).toQ : ℝ) ≤ ((L0410Wq i).toQ : ℝ) := by
  intro i
  have h : (L0410Cq i).toQ - (L0410Lo i).toQ ≤ (L0410Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0410Hwhi : ∀ i, ((L0410Hi i).toQ : ℝ) - ((L0410Cq i).toQ : ℝ) ≤ ((L0410Wq i).toQ : ℝ) := by
  intro i
  have h : (L0410Hi i).toQ - (L0410Cq i).toQ ≤ (L0410Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0410Ctx : NLCtx L0410Cert :=
  mkCtx L0410Cert L0410Hlo L0410Hhi L0410Hwlo L0410Hwhi

/-- **The packed terminal accepts `L0410`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0410Term : pCheckTerm L0410W L0410Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0410TermPos : ∀ x ∈ L0410Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0410Ctx) L0410W_le L0410W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0410Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0410Shape pshapes_len)
    L0410Shape hpos hfoldPS L0410Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0410Bank {x : Fin 6 → ℝ} (hx : x ∈ L0410Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0410TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0411 -/

def L0411Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0411Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(208691 : Int), 99999⟩]
def L0411Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0411Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0411Cert : NLICert6 := mkRad2Cert L0411Lo L0411Hi L0411Cq L0411Wq

def L0411W : Fin 6 → PInt := rad2W L0411Cert

theorem L0411W_le : ∀ i, (L0411Cert.wq i).toQ ≤ (L0411W i).toQ := rad2W_le _

theorem L0411W_nonneg : ∀ i, 0 ≤ (L0411Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0411Wq i).toQ := by fin_cases i <;> norm_num [L0411Wq, QR.toQ]
  exact h

theorem L0411Shape : L0411Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0411Hlo : ∀ i, ((L0411Lo i).toQ : ℝ) ≤ ((L0411Cq i).toQ : ℝ) := by
  intro i
  have h : (L0411Lo i).toQ ≤ (L0411Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0411Hhi : ∀ i, ((L0411Cq i).toQ : ℝ) ≤ ((L0411Hi i).toQ : ℝ) := by
  intro i
  have h : (L0411Cq i).toQ ≤ (L0411Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0411Hwlo : ∀ i, ((L0411Cq i).toQ : ℝ) - ((L0411Lo i).toQ : ℝ) ≤ ((L0411Wq i).toQ : ℝ) := by
  intro i
  have h : (L0411Cq i).toQ - (L0411Lo i).toQ ≤ (L0411Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0411Hwhi : ∀ i, ((L0411Hi i).toQ : ℝ) - ((L0411Cq i).toQ : ℝ) ≤ ((L0411Wq i).toQ : ℝ) := by
  intro i
  have h : (L0411Hi i).toQ - (L0411Cq i).toQ ≤ (L0411Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0411Ctx : NLCtx L0411Cert :=
  mkCtx L0411Cert L0411Hlo L0411Hhi L0411Hwlo L0411Hwhi

/-- **The packed terminal accepts `L0411`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0411Term : pCheckTerm L0411W L0411Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0411TermPos : ∀ x ∈ L0411Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0411Ctx) L0411W_le L0411W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0411Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0411Shape pshapes_len)
    L0411Shape hpos hfoldPS L0411Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0411Bank {x : Fin 6 → ℝ} (hx : x ∈ L0411Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0411TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0412 -/

def L0412Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0412Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0412Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0412Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0412Cert : NLICert6 := mkRad2Cert L0412Lo L0412Hi L0412Cq L0412Wq

def L0412W : Fin 6 → PInt := rad2W L0412Cert

theorem L0412W_le : ∀ i, (L0412Cert.wq i).toQ ≤ (L0412W i).toQ := rad2W_le _

theorem L0412W_nonneg : ∀ i, 0 ≤ (L0412Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0412Wq i).toQ := by fin_cases i <;> norm_num [L0412Wq, QR.toQ]
  exact h

theorem L0412Shape : L0412Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0412Hlo : ∀ i, ((L0412Lo i).toQ : ℝ) ≤ ((L0412Cq i).toQ : ℝ) := by
  intro i
  have h : (L0412Lo i).toQ ≤ (L0412Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0412Hhi : ∀ i, ((L0412Cq i).toQ : ℝ) ≤ ((L0412Hi i).toQ : ℝ) := by
  intro i
  have h : (L0412Cq i).toQ ≤ (L0412Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0412Hwlo : ∀ i, ((L0412Cq i).toQ : ℝ) - ((L0412Lo i).toQ : ℝ) ≤ ((L0412Wq i).toQ : ℝ) := by
  intro i
  have h : (L0412Cq i).toQ - (L0412Lo i).toQ ≤ (L0412Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0412Hwhi : ∀ i, ((L0412Hi i).toQ : ℝ) - ((L0412Cq i).toQ : ℝ) ≤ ((L0412Wq i).toQ : ℝ) := by
  intro i
  have h : (L0412Hi i).toQ - (L0412Cq i).toQ ≤ (L0412Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0412Ctx : NLCtx L0412Cert :=
  mkCtx L0412Cert L0412Hlo L0412Hhi L0412Hwlo L0412Hwhi

/-- **The packed terminal accepts `L0412`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0412Term : pCheckTerm L0412W L0412Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0412TermPos : ∀ x ∈ L0412Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0412Ctx) L0412W_le L0412W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0412Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0412Shape pshapes_len)
    L0412Shape hpos hfoldPS L0412Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0412Bank {x : Fin 6 → ℝ} (hx : x ∈ L0412Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0412TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0413 -/

def L0413Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0413Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0413Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0413Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0413Cert : NLICert6 := mkRad2Cert L0413Lo L0413Hi L0413Cq L0413Wq

def L0413W : Fin 6 → PInt := rad2W L0413Cert

theorem L0413W_le : ∀ i, (L0413Cert.wq i).toQ ≤ (L0413W i).toQ := rad2W_le _

theorem L0413W_nonneg : ∀ i, 0 ≤ (L0413Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0413Wq i).toQ := by fin_cases i <;> norm_num [L0413Wq, QR.toQ]
  exact h

theorem L0413Shape : L0413Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0413Hlo : ∀ i, ((L0413Lo i).toQ : ℝ) ≤ ((L0413Cq i).toQ : ℝ) := by
  intro i
  have h : (L0413Lo i).toQ ≤ (L0413Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0413Hhi : ∀ i, ((L0413Cq i).toQ : ℝ) ≤ ((L0413Hi i).toQ : ℝ) := by
  intro i
  have h : (L0413Cq i).toQ ≤ (L0413Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0413Hwlo : ∀ i, ((L0413Cq i).toQ : ℝ) - ((L0413Lo i).toQ : ℝ) ≤ ((L0413Wq i).toQ : ℝ) := by
  intro i
  have h : (L0413Cq i).toQ - (L0413Lo i).toQ ≤ (L0413Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0413Hwhi : ∀ i, ((L0413Hi i).toQ : ℝ) - ((L0413Cq i).toQ : ℝ) ≤ ((L0413Wq i).toQ : ℝ) := by
  intro i
  have h : (L0413Hi i).toQ - (L0413Cq i).toQ ≤ (L0413Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0413Ctx : NLCtx L0413Cert :=
  mkCtx L0413Cert L0413Hlo L0413Hhi L0413Hwlo L0413Hwhi

/-- **The packed terminal accepts `L0413`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0413Term : pCheckTerm L0413W L0413Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0413TermPos : ∀ x ∈ L0413Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0413Ctx) L0413W_le L0413W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0413Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0413Shape pshapes_len)
    L0413Shape hpos hfoldPS L0413Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0413Bank {x : Fin 6 → ℝ} (hx : x ∈ L0413Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0413TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0414 -/

def L0414Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0414Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(208691 : Int), 99999⟩]
def L0414Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0414Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0414Cert : NLICert6 := mkRad2Cert L0414Lo L0414Hi L0414Cq L0414Wq

def L0414W : Fin 6 → PInt := rad2W L0414Cert

theorem L0414W_le : ∀ i, (L0414Cert.wq i).toQ ≤ (L0414W i).toQ := rad2W_le _

theorem L0414W_nonneg : ∀ i, 0 ≤ (L0414Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0414Wq i).toQ := by fin_cases i <;> norm_num [L0414Wq, QR.toQ]
  exact h

theorem L0414Shape : L0414Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0414Hlo : ∀ i, ((L0414Lo i).toQ : ℝ) ≤ ((L0414Cq i).toQ : ℝ) := by
  intro i
  have h : (L0414Lo i).toQ ≤ (L0414Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0414Hhi : ∀ i, ((L0414Cq i).toQ : ℝ) ≤ ((L0414Hi i).toQ : ℝ) := by
  intro i
  have h : (L0414Cq i).toQ ≤ (L0414Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0414Hwlo : ∀ i, ((L0414Cq i).toQ : ℝ) - ((L0414Lo i).toQ : ℝ) ≤ ((L0414Wq i).toQ : ℝ) := by
  intro i
  have h : (L0414Cq i).toQ - (L0414Lo i).toQ ≤ (L0414Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0414Hwhi : ∀ i, ((L0414Hi i).toQ : ℝ) - ((L0414Cq i).toQ : ℝ) ≤ ((L0414Wq i).toQ : ℝ) := by
  intro i
  have h : (L0414Hi i).toQ - (L0414Cq i).toQ ≤ (L0414Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0414Ctx : NLCtx L0414Cert :=
  mkCtx L0414Cert L0414Hlo L0414Hhi L0414Hwlo L0414Hwhi

/-- **The packed terminal accepts `L0414`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0414Term : pCheckTerm L0414W L0414Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0414TermPos : ∀ x ∈ L0414Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0414Ctx) L0414W_le L0414W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0414Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0414Shape pshapes_len)
    L0414Shape hpos hfoldPS L0414Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0414Bank {x : Fin 6 → ℝ} (hx : x ∈ L0414Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0414TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0415 -/

def L0415Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0415Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(208691 : Int), 99999⟩]
def L0415Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0415Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0415Cert : NLICert6 := mkRad2Cert L0415Lo L0415Hi L0415Cq L0415Wq

def L0415W : Fin 6 → PInt := rad2W L0415Cert

theorem L0415W_le : ∀ i, (L0415Cert.wq i).toQ ≤ (L0415W i).toQ := rad2W_le _

theorem L0415W_nonneg : ∀ i, 0 ≤ (L0415Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0415Wq i).toQ := by fin_cases i <;> norm_num [L0415Wq, QR.toQ]
  exact h

theorem L0415Shape : L0415Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0415Hlo : ∀ i, ((L0415Lo i).toQ : ℝ) ≤ ((L0415Cq i).toQ : ℝ) := by
  intro i
  have h : (L0415Lo i).toQ ≤ (L0415Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0415Hhi : ∀ i, ((L0415Cq i).toQ : ℝ) ≤ ((L0415Hi i).toQ : ℝ) := by
  intro i
  have h : (L0415Cq i).toQ ≤ (L0415Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0415Hwlo : ∀ i, ((L0415Cq i).toQ : ℝ) - ((L0415Lo i).toQ : ℝ) ≤ ((L0415Wq i).toQ : ℝ) := by
  intro i
  have h : (L0415Cq i).toQ - (L0415Lo i).toQ ≤ (L0415Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0415Hwhi : ∀ i, ((L0415Hi i).toQ : ℝ) - ((L0415Cq i).toQ : ℝ) ≤ ((L0415Wq i).toQ : ℝ) := by
  intro i
  have h : (L0415Hi i).toQ - (L0415Cq i).toQ ≤ (L0415Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0415Ctx : NLCtx L0415Cert :=
  mkCtx L0415Cert L0415Hlo L0415Hhi L0415Hwlo L0415Hwhi

/-- **The packed terminal accepts `L0415`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0415Term : pCheckTerm L0415W L0415Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0415TermPos : ∀ x ∈ L0415Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0415Ctx) L0415W_le L0415W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0415Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0415Shape pshapes_len)
    L0415Shape hpos hfoldPS L0415Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0415Bank {x : Fin 6 → ℝ} (hx : x ∈ L0415Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0415TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
