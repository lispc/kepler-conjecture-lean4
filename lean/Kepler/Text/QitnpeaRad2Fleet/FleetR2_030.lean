/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_030 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0480 -/

def L0480Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0480Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0480Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0480Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0480Cert : NLICert6 := mkRad2Cert L0480Lo L0480Hi L0480Cq L0480Wq

def L0480W : Fin 6 → PInt := rad2W L0480Cert

theorem L0480W_le : ∀ i, (L0480Cert.wq i).toQ ≤ (L0480W i).toQ := rad2W_le _

theorem L0480W_nonneg : ∀ i, 0 ≤ (L0480Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0480Wq i).toQ := by fin_cases i <;> norm_num [L0480Wq, QR.toQ]
  exact h

theorem L0480Shape : L0480Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0480Hlo : ∀ i, ((L0480Lo i).toQ : ℝ) ≤ ((L0480Cq i).toQ : ℝ) := by
  intro i
  have h : (L0480Lo i).toQ ≤ (L0480Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0480Hhi : ∀ i, ((L0480Cq i).toQ : ℝ) ≤ ((L0480Hi i).toQ : ℝ) := by
  intro i
  have h : (L0480Cq i).toQ ≤ (L0480Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0480Hwlo : ∀ i, ((L0480Cq i).toQ : ℝ) - ((L0480Lo i).toQ : ℝ) ≤ ((L0480Wq i).toQ : ℝ) := by
  intro i
  have h : (L0480Cq i).toQ - (L0480Lo i).toQ ≤ (L0480Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0480Hwhi : ∀ i, ((L0480Hi i).toQ : ℝ) - ((L0480Cq i).toQ : ℝ) ≤ ((L0480Wq i).toQ : ℝ) := by
  intro i
  have h : (L0480Hi i).toQ - (L0480Cq i).toQ ≤ (L0480Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0480Ctx : NLCtx L0480Cert :=
  mkCtx L0480Cert L0480Hlo L0480Hhi L0480Hwlo L0480Hwhi

/-- **The packed terminal accepts `L0480`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0480Term : pCheckTerm L0480W L0480Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0480TermPos : ∀ x ∈ L0480Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0480Ctx) L0480W_le L0480W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0480Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0480Shape pshapes_len)
    L0480Shape hpos hfoldPS L0480Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0480Bank {x : Fin 6 → ℝ} (hx : x ∈ L0480Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0480TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0481 -/

def L0481Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0481Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0481Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0481Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0481Cert : NLICert6 := mkRad2Cert L0481Lo L0481Hi L0481Cq L0481Wq

def L0481W : Fin 6 → PInt := rad2W L0481Cert

theorem L0481W_le : ∀ i, (L0481Cert.wq i).toQ ≤ (L0481W i).toQ := rad2W_le _

theorem L0481W_nonneg : ∀ i, 0 ≤ (L0481Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0481Wq i).toQ := by fin_cases i <;> norm_num [L0481Wq, QR.toQ]
  exact h

theorem L0481Shape : L0481Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0481Hlo : ∀ i, ((L0481Lo i).toQ : ℝ) ≤ ((L0481Cq i).toQ : ℝ) := by
  intro i
  have h : (L0481Lo i).toQ ≤ (L0481Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0481Hhi : ∀ i, ((L0481Cq i).toQ : ℝ) ≤ ((L0481Hi i).toQ : ℝ) := by
  intro i
  have h : (L0481Cq i).toQ ≤ (L0481Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0481Hwlo : ∀ i, ((L0481Cq i).toQ : ℝ) - ((L0481Lo i).toQ : ℝ) ≤ ((L0481Wq i).toQ : ℝ) := by
  intro i
  have h : (L0481Cq i).toQ - (L0481Lo i).toQ ≤ (L0481Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0481Hwhi : ∀ i, ((L0481Hi i).toQ : ℝ) - ((L0481Cq i).toQ : ℝ) ≤ ((L0481Wq i).toQ : ℝ) := by
  intro i
  have h : (L0481Hi i).toQ - (L0481Cq i).toQ ≤ (L0481Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0481Ctx : NLCtx L0481Cert :=
  mkCtx L0481Cert L0481Hlo L0481Hhi L0481Hwlo L0481Hwhi

/-- **The packed terminal accepts `L0481`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0481Term : pCheckTerm L0481W L0481Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0481TermPos : ∀ x ∈ L0481Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0481Ctx) L0481W_le L0481W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0481Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0481Shape pshapes_len)
    L0481Shape hpos hfoldPS L0481Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0481Bank {x : Fin 6 → ℝ} (hx : x ∈ L0481Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0481TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0482 -/

def L0482Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0482Hi : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0482Cq : Fin 6 → QR := ![⟨(411017 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0482Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0482Cert : NLICert6 := mkRad2Cert L0482Lo L0482Hi L0482Cq L0482Wq

def L0482W : Fin 6 → PInt := rad2W L0482Cert

theorem L0482W_le : ∀ i, (L0482Cert.wq i).toQ ≤ (L0482W i).toQ := rad2W_le _

theorem L0482W_nonneg : ∀ i, 0 ≤ (L0482Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0482Wq i).toQ := by fin_cases i <;> norm_num [L0482Wq, QR.toQ]
  exact h

theorem L0482Shape : L0482Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0482Hlo : ∀ i, ((L0482Lo i).toQ : ℝ) ≤ ((L0482Cq i).toQ : ℝ) := by
  intro i
  have h : (L0482Lo i).toQ ≤ (L0482Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0482Hhi : ∀ i, ((L0482Cq i).toQ : ℝ) ≤ ((L0482Hi i).toQ : ℝ) := by
  intro i
  have h : (L0482Cq i).toQ ≤ (L0482Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0482Hwlo : ∀ i, ((L0482Cq i).toQ : ℝ) - ((L0482Lo i).toQ : ℝ) ≤ ((L0482Wq i).toQ : ℝ) := by
  intro i
  have h : (L0482Cq i).toQ - (L0482Lo i).toQ ≤ (L0482Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0482Hwhi : ∀ i, ((L0482Hi i).toQ : ℝ) - ((L0482Cq i).toQ : ℝ) ≤ ((L0482Wq i).toQ : ℝ) := by
  intro i
  have h : (L0482Hi i).toQ - (L0482Cq i).toQ ≤ (L0482Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0482Ctx : NLCtx L0482Cert :=
  mkCtx L0482Cert L0482Hlo L0482Hhi L0482Hwlo L0482Hwhi

/-- **The packed terminal accepts `L0482`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0482Term : pCheckTerm L0482W L0482Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0482TermPos : ∀ x ∈ L0482Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0482Ctx) L0482W_le L0482W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0482Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0482Shape pshapes_len)
    L0482Shape hpos hfoldPS L0482Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0482Bank {x : Fin 6 → ℝ} (hx : x ∈ L0482Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0482TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0483 -/

def L0483Lo : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0483Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0483Cq : Fin 6 → QR := ![⟨(414763 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0483Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0483Cert : NLICert6 := mkRad2Cert L0483Lo L0483Hi L0483Cq L0483Wq

def L0483W : Fin 6 → PInt := rad2W L0483Cert

theorem L0483W_le : ∀ i, (L0483Cert.wq i).toQ ≤ (L0483W i).toQ := rad2W_le _

theorem L0483W_nonneg : ∀ i, 0 ≤ (L0483Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0483Wq i).toQ := by fin_cases i <;> norm_num [L0483Wq, QR.toQ]
  exact h

theorem L0483Shape : L0483Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0483Hlo : ∀ i, ((L0483Lo i).toQ : ℝ) ≤ ((L0483Cq i).toQ : ℝ) := by
  intro i
  have h : (L0483Lo i).toQ ≤ (L0483Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0483Hhi : ∀ i, ((L0483Cq i).toQ : ℝ) ≤ ((L0483Hi i).toQ : ℝ) := by
  intro i
  have h : (L0483Cq i).toQ ≤ (L0483Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0483Hwlo : ∀ i, ((L0483Cq i).toQ : ℝ) - ((L0483Lo i).toQ : ℝ) ≤ ((L0483Wq i).toQ : ℝ) := by
  intro i
  have h : (L0483Cq i).toQ - (L0483Lo i).toQ ≤ (L0483Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0483Hwhi : ∀ i, ((L0483Hi i).toQ : ℝ) - ((L0483Cq i).toQ : ℝ) ≤ ((L0483Wq i).toQ : ℝ) := by
  intro i
  have h : (L0483Hi i).toQ - (L0483Cq i).toQ ≤ (L0483Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0483Ctx : NLCtx L0483Cert :=
  mkCtx L0483Cert L0483Hlo L0483Hhi L0483Hwlo L0483Hwhi

/-- **The packed terminal accepts `L0483`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0483Term : pCheckTerm L0483W L0483Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0483TermPos : ∀ x ∈ L0483Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0483Ctx) L0483W_le L0483W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0483Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0483Shape pshapes_len)
    L0483Shape hpos hfoldPS L0483Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0483Bank {x : Fin 6 → ℝ} (hx : x ∈ L0483Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0483TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0484 -/

def L0484Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0484Hi : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0484Cq : Fin 6 → QR := ![⟨(411017 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0484Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0484Cert : NLICert6 := mkRad2Cert L0484Lo L0484Hi L0484Cq L0484Wq

def L0484W : Fin 6 → PInt := rad2W L0484Cert

theorem L0484W_le : ∀ i, (L0484Cert.wq i).toQ ≤ (L0484W i).toQ := rad2W_le _

theorem L0484W_nonneg : ∀ i, 0 ≤ (L0484Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0484Wq i).toQ := by fin_cases i <;> norm_num [L0484Wq, QR.toQ]
  exact h

theorem L0484Shape : L0484Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0484Hlo : ∀ i, ((L0484Lo i).toQ : ℝ) ≤ ((L0484Cq i).toQ : ℝ) := by
  intro i
  have h : (L0484Lo i).toQ ≤ (L0484Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0484Hhi : ∀ i, ((L0484Cq i).toQ : ℝ) ≤ ((L0484Hi i).toQ : ℝ) := by
  intro i
  have h : (L0484Cq i).toQ ≤ (L0484Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0484Hwlo : ∀ i, ((L0484Cq i).toQ : ℝ) - ((L0484Lo i).toQ : ℝ) ≤ ((L0484Wq i).toQ : ℝ) := by
  intro i
  have h : (L0484Cq i).toQ - (L0484Lo i).toQ ≤ (L0484Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0484Hwhi : ∀ i, ((L0484Hi i).toQ : ℝ) - ((L0484Cq i).toQ : ℝ) ≤ ((L0484Wq i).toQ : ℝ) := by
  intro i
  have h : (L0484Hi i).toQ - (L0484Cq i).toQ ≤ (L0484Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0484Ctx : NLCtx L0484Cert :=
  mkCtx L0484Cert L0484Hlo L0484Hhi L0484Hwlo L0484Hwhi

/-- **The packed terminal accepts `L0484`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0484Term : pCheckTerm L0484W L0484Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0484TermPos : ∀ x ∈ L0484Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0484Ctx) L0484W_le L0484W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0484Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0484Shape pshapes_len)
    L0484Shape hpos hfoldPS L0484Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0484Bank {x : Fin 6 → ℝ} (hx : x ∈ L0484Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0484TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0485 -/

def L0485Lo : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0485Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0485Cq : Fin 6 → QR := ![⟨(414763 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0485Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0485Cert : NLICert6 := mkRad2Cert L0485Lo L0485Hi L0485Cq L0485Wq

def L0485W : Fin 6 → PInt := rad2W L0485Cert

theorem L0485W_le : ∀ i, (L0485Cert.wq i).toQ ≤ (L0485W i).toQ := rad2W_le _

theorem L0485W_nonneg : ∀ i, 0 ≤ (L0485Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0485Wq i).toQ := by fin_cases i <;> norm_num [L0485Wq, QR.toQ]
  exact h

theorem L0485Shape : L0485Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0485Hlo : ∀ i, ((L0485Lo i).toQ : ℝ) ≤ ((L0485Cq i).toQ : ℝ) := by
  intro i
  have h : (L0485Lo i).toQ ≤ (L0485Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0485Hhi : ∀ i, ((L0485Cq i).toQ : ℝ) ≤ ((L0485Hi i).toQ : ℝ) := by
  intro i
  have h : (L0485Cq i).toQ ≤ (L0485Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0485Hwlo : ∀ i, ((L0485Cq i).toQ : ℝ) - ((L0485Lo i).toQ : ℝ) ≤ ((L0485Wq i).toQ : ℝ) := by
  intro i
  have h : (L0485Cq i).toQ - (L0485Lo i).toQ ≤ (L0485Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0485Hwhi : ∀ i, ((L0485Hi i).toQ : ℝ) - ((L0485Cq i).toQ : ℝ) ≤ ((L0485Wq i).toQ : ℝ) := by
  intro i
  have h : (L0485Hi i).toQ - (L0485Cq i).toQ ≤ (L0485Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0485Ctx : NLCtx L0485Cert :=
  mkCtx L0485Cert L0485Hlo L0485Hhi L0485Hwlo L0485Hwhi

/-- **The packed terminal accepts `L0485`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0485Term : pCheckTerm L0485W L0485Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0485TermPos : ∀ x ∈ L0485Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0485Ctx) L0485W_le L0485W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0485Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0485Shape pshapes_len)
    L0485Shape hpos hfoldPS L0485Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0485Bank {x : Fin 6 → ℝ} (hx : x ∈ L0485Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0485TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0486 -/

def L0486Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0486Hi : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0486Cq : Fin 6 → QR := ![⟨(411017 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0486Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0486Cert : NLICert6 := mkRad2Cert L0486Lo L0486Hi L0486Cq L0486Wq

def L0486W : Fin 6 → PInt := rad2W L0486Cert

theorem L0486W_le : ∀ i, (L0486Cert.wq i).toQ ≤ (L0486W i).toQ := rad2W_le _

theorem L0486W_nonneg : ∀ i, 0 ≤ (L0486Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0486Wq i).toQ := by fin_cases i <;> norm_num [L0486Wq, QR.toQ]
  exact h

theorem L0486Shape : L0486Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0486Hlo : ∀ i, ((L0486Lo i).toQ : ℝ) ≤ ((L0486Cq i).toQ : ℝ) := by
  intro i
  have h : (L0486Lo i).toQ ≤ (L0486Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0486Hhi : ∀ i, ((L0486Cq i).toQ : ℝ) ≤ ((L0486Hi i).toQ : ℝ) := by
  intro i
  have h : (L0486Cq i).toQ ≤ (L0486Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0486Hwlo : ∀ i, ((L0486Cq i).toQ : ℝ) - ((L0486Lo i).toQ : ℝ) ≤ ((L0486Wq i).toQ : ℝ) := by
  intro i
  have h : (L0486Cq i).toQ - (L0486Lo i).toQ ≤ (L0486Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0486Hwhi : ∀ i, ((L0486Hi i).toQ : ℝ) - ((L0486Cq i).toQ : ℝ) ≤ ((L0486Wq i).toQ : ℝ) := by
  intro i
  have h : (L0486Hi i).toQ - (L0486Cq i).toQ ≤ (L0486Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0486Ctx : NLCtx L0486Cert :=
  mkCtx L0486Cert L0486Hlo L0486Hhi L0486Hwlo L0486Hwhi

/-- **The packed terminal accepts `L0486`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0486Term : pCheckTerm L0486W L0486Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0486TermPos : ∀ x ∈ L0486Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0486Ctx) L0486W_le L0486W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0486Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0486Shape pshapes_len)
    L0486Shape hpos hfoldPS L0486Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0486Bank {x : Fin 6 → ℝ} (hx : x ∈ L0486Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0486TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0487 -/

def L0487Lo : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0487Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0487Cq : Fin 6 → QR := ![⟨(414763 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0487Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0487Cert : NLICert6 := mkRad2Cert L0487Lo L0487Hi L0487Cq L0487Wq

def L0487W : Fin 6 → PInt := rad2W L0487Cert

theorem L0487W_le : ∀ i, (L0487Cert.wq i).toQ ≤ (L0487W i).toQ := rad2W_le _

theorem L0487W_nonneg : ∀ i, 0 ≤ (L0487Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0487Wq i).toQ := by fin_cases i <;> norm_num [L0487Wq, QR.toQ]
  exact h

theorem L0487Shape : L0487Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0487Hlo : ∀ i, ((L0487Lo i).toQ : ℝ) ≤ ((L0487Cq i).toQ : ℝ) := by
  intro i
  have h : (L0487Lo i).toQ ≤ (L0487Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0487Hhi : ∀ i, ((L0487Cq i).toQ : ℝ) ≤ ((L0487Hi i).toQ : ℝ) := by
  intro i
  have h : (L0487Cq i).toQ ≤ (L0487Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0487Hwlo : ∀ i, ((L0487Cq i).toQ : ℝ) - ((L0487Lo i).toQ : ℝ) ≤ ((L0487Wq i).toQ : ℝ) := by
  intro i
  have h : (L0487Cq i).toQ - (L0487Lo i).toQ ≤ (L0487Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0487Hwhi : ∀ i, ((L0487Hi i).toQ : ℝ) - ((L0487Cq i).toQ : ℝ) ≤ ((L0487Wq i).toQ : ℝ) := by
  intro i
  have h : (L0487Hi i).toQ - (L0487Cq i).toQ ≤ (L0487Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0487Ctx : NLCtx L0487Cert :=
  mkCtx L0487Cert L0487Hlo L0487Hhi L0487Hwlo L0487Hwhi

/-- **The packed terminal accepts `L0487`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0487Term : pCheckTerm L0487W L0487Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0487TermPos : ∀ x ∈ L0487Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0487Ctx) L0487W_le L0487W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0487Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0487Shape pshapes_len)
    L0487Shape hpos hfoldPS L0487Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0487Bank {x : Fin 6 → ℝ} (hx : x ∈ L0487Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0487TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0488 -/

def L0488Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0488Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0488Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0488Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0488Cert : NLICert6 := mkRad2Cert L0488Lo L0488Hi L0488Cq L0488Wq

def L0488W : Fin 6 → PInt := rad2W L0488Cert

theorem L0488W_le : ∀ i, (L0488Cert.wq i).toQ ≤ (L0488W i).toQ := rad2W_le _

theorem L0488W_nonneg : ∀ i, 0 ≤ (L0488Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0488Wq i).toQ := by fin_cases i <;> norm_num [L0488Wq, QR.toQ]
  exact h

theorem L0488Shape : L0488Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0488Hlo : ∀ i, ((L0488Lo i).toQ : ℝ) ≤ ((L0488Cq i).toQ : ℝ) := by
  intro i
  have h : (L0488Lo i).toQ ≤ (L0488Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0488Hhi : ∀ i, ((L0488Cq i).toQ : ℝ) ≤ ((L0488Hi i).toQ : ℝ) := by
  intro i
  have h : (L0488Cq i).toQ ≤ (L0488Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0488Hwlo : ∀ i, ((L0488Cq i).toQ : ℝ) - ((L0488Lo i).toQ : ℝ) ≤ ((L0488Wq i).toQ : ℝ) := by
  intro i
  have h : (L0488Cq i).toQ - (L0488Lo i).toQ ≤ (L0488Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0488Hwhi : ∀ i, ((L0488Hi i).toQ : ℝ) - ((L0488Cq i).toQ : ℝ) ≤ ((L0488Wq i).toQ : ℝ) := by
  intro i
  have h : (L0488Hi i).toQ - (L0488Cq i).toQ ≤ (L0488Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0488Ctx : NLCtx L0488Cert :=
  mkCtx L0488Cert L0488Hlo L0488Hhi L0488Hwlo L0488Hwhi

/-- **The packed terminal accepts `L0488`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0488Term : pCheckTerm L0488W L0488Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0488TermPos : ∀ x ∈ L0488Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0488Ctx) L0488W_le L0488W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0488Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0488Shape pshapes_len)
    L0488Shape hpos hfoldPS L0488Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0488Bank {x : Fin 6 → ℝ} (hx : x ∈ L0488Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0488TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0489 -/

def L0489Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0489Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0489Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0489Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0489Cert : NLICert6 := mkRad2Cert L0489Lo L0489Hi L0489Cq L0489Wq

def L0489W : Fin 6 → PInt := rad2W L0489Cert

theorem L0489W_le : ∀ i, (L0489Cert.wq i).toQ ≤ (L0489W i).toQ := rad2W_le _

theorem L0489W_nonneg : ∀ i, 0 ≤ (L0489Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0489Wq i).toQ := by fin_cases i <;> norm_num [L0489Wq, QR.toQ]
  exact h

theorem L0489Shape : L0489Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0489Hlo : ∀ i, ((L0489Lo i).toQ : ℝ) ≤ ((L0489Cq i).toQ : ℝ) := by
  intro i
  have h : (L0489Lo i).toQ ≤ (L0489Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0489Hhi : ∀ i, ((L0489Cq i).toQ : ℝ) ≤ ((L0489Hi i).toQ : ℝ) := by
  intro i
  have h : (L0489Cq i).toQ ≤ (L0489Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0489Hwlo : ∀ i, ((L0489Cq i).toQ : ℝ) - ((L0489Lo i).toQ : ℝ) ≤ ((L0489Wq i).toQ : ℝ) := by
  intro i
  have h : (L0489Cq i).toQ - (L0489Lo i).toQ ≤ (L0489Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0489Hwhi : ∀ i, ((L0489Hi i).toQ : ℝ) - ((L0489Cq i).toQ : ℝ) ≤ ((L0489Wq i).toQ : ℝ) := by
  intro i
  have h : (L0489Hi i).toQ - (L0489Cq i).toQ ≤ (L0489Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0489Ctx : NLCtx L0489Cert :=
  mkCtx L0489Cert L0489Hlo L0489Hhi L0489Hwlo L0489Hwhi

/-- **The packed terminal accepts `L0489`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0489Term : pCheckTerm L0489W L0489Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0489TermPos : ∀ x ∈ L0489Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0489Ctx) L0489W_le L0489W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0489Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0489Shape pshapes_len)
    L0489Shape hpos hfoldPS L0489Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0489Bank {x : Fin 6 → ℝ} (hx : x ∈ L0489Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0489TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0490 -/

def L0490Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0490Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0490Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0490Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0490Cert : NLICert6 := mkRad2Cert L0490Lo L0490Hi L0490Cq L0490Wq

def L0490W : Fin 6 → PInt := rad2W L0490Cert

theorem L0490W_le : ∀ i, (L0490Cert.wq i).toQ ≤ (L0490W i).toQ := rad2W_le _

theorem L0490W_nonneg : ∀ i, 0 ≤ (L0490Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0490Wq i).toQ := by fin_cases i <;> norm_num [L0490Wq, QR.toQ]
  exact h

theorem L0490Shape : L0490Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0490Hlo : ∀ i, ((L0490Lo i).toQ : ℝ) ≤ ((L0490Cq i).toQ : ℝ) := by
  intro i
  have h : (L0490Lo i).toQ ≤ (L0490Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0490Hhi : ∀ i, ((L0490Cq i).toQ : ℝ) ≤ ((L0490Hi i).toQ : ℝ) := by
  intro i
  have h : (L0490Cq i).toQ ≤ (L0490Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0490Hwlo : ∀ i, ((L0490Cq i).toQ : ℝ) - ((L0490Lo i).toQ : ℝ) ≤ ((L0490Wq i).toQ : ℝ) := by
  intro i
  have h : (L0490Cq i).toQ - (L0490Lo i).toQ ≤ (L0490Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0490Hwhi : ∀ i, ((L0490Hi i).toQ : ℝ) - ((L0490Cq i).toQ : ℝ) ≤ ((L0490Wq i).toQ : ℝ) := by
  intro i
  have h : (L0490Hi i).toQ - (L0490Cq i).toQ ≤ (L0490Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0490Ctx : NLCtx L0490Cert :=
  mkCtx L0490Cert L0490Hlo L0490Hhi L0490Hwlo L0490Hwhi

/-- **The packed terminal accepts `L0490`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0490Term : pCheckTerm L0490W L0490Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0490TermPos : ∀ x ∈ L0490Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0490Ctx) L0490W_le L0490W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0490Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0490Shape pshapes_len)
    L0490Shape hpos hfoldPS L0490Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0490Bank {x : Fin 6 → ℝ} (hx : x ∈ L0490Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0490TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0491 -/

def L0491Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0491Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0491Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0491Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0491Cert : NLICert6 := mkRad2Cert L0491Lo L0491Hi L0491Cq L0491Wq

def L0491W : Fin 6 → PInt := rad2W L0491Cert

theorem L0491W_le : ∀ i, (L0491Cert.wq i).toQ ≤ (L0491W i).toQ := rad2W_le _

theorem L0491W_nonneg : ∀ i, 0 ≤ (L0491Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0491Wq i).toQ := by fin_cases i <;> norm_num [L0491Wq, QR.toQ]
  exact h

theorem L0491Shape : L0491Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0491Hlo : ∀ i, ((L0491Lo i).toQ : ℝ) ≤ ((L0491Cq i).toQ : ℝ) := by
  intro i
  have h : (L0491Lo i).toQ ≤ (L0491Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0491Hhi : ∀ i, ((L0491Cq i).toQ : ℝ) ≤ ((L0491Hi i).toQ : ℝ) := by
  intro i
  have h : (L0491Cq i).toQ ≤ (L0491Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0491Hwlo : ∀ i, ((L0491Cq i).toQ : ℝ) - ((L0491Lo i).toQ : ℝ) ≤ ((L0491Wq i).toQ : ℝ) := by
  intro i
  have h : (L0491Cq i).toQ - (L0491Lo i).toQ ≤ (L0491Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0491Hwhi : ∀ i, ((L0491Hi i).toQ : ℝ) - ((L0491Cq i).toQ : ℝ) ≤ ((L0491Wq i).toQ : ℝ) := by
  intro i
  have h : (L0491Hi i).toQ - (L0491Cq i).toQ ≤ (L0491Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0491Ctx : NLCtx L0491Cert :=
  mkCtx L0491Cert L0491Hlo L0491Hhi L0491Hwlo L0491Hwhi

/-- **The packed terminal accepts `L0491`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0491Term : pCheckTerm L0491W L0491Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0491TermPos : ∀ x ∈ L0491Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0491Ctx) L0491W_le L0491W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0491Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0491Shape pshapes_len)
    L0491Shape hpos hfoldPS L0491Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0491Bank {x : Fin 6 → ℝ} (hx : x ∈ L0491Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0491TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0492 -/

def L0492Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0492Hi : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0492Cq : Fin 6 → QR := ![⟨(411017 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0492Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0492Cert : NLICert6 := mkRad2Cert L0492Lo L0492Hi L0492Cq L0492Wq

def L0492W : Fin 6 → PInt := rad2W L0492Cert

theorem L0492W_le : ∀ i, (L0492Cert.wq i).toQ ≤ (L0492W i).toQ := rad2W_le _

theorem L0492W_nonneg : ∀ i, 0 ≤ (L0492Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0492Wq i).toQ := by fin_cases i <;> norm_num [L0492Wq, QR.toQ]
  exact h

theorem L0492Shape : L0492Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0492Hlo : ∀ i, ((L0492Lo i).toQ : ℝ) ≤ ((L0492Cq i).toQ : ℝ) := by
  intro i
  have h : (L0492Lo i).toQ ≤ (L0492Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0492Hhi : ∀ i, ((L0492Cq i).toQ : ℝ) ≤ ((L0492Hi i).toQ : ℝ) := by
  intro i
  have h : (L0492Cq i).toQ ≤ (L0492Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0492Hwlo : ∀ i, ((L0492Cq i).toQ : ℝ) - ((L0492Lo i).toQ : ℝ) ≤ ((L0492Wq i).toQ : ℝ) := by
  intro i
  have h : (L0492Cq i).toQ - (L0492Lo i).toQ ≤ (L0492Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0492Hwhi : ∀ i, ((L0492Hi i).toQ : ℝ) - ((L0492Cq i).toQ : ℝ) ≤ ((L0492Wq i).toQ : ℝ) := by
  intro i
  have h : (L0492Hi i).toQ - (L0492Cq i).toQ ≤ (L0492Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0492Ctx : NLCtx L0492Cert :=
  mkCtx L0492Cert L0492Hlo L0492Hhi L0492Hwlo L0492Hwhi

/-- **The packed terminal accepts `L0492`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0492Term : pCheckTerm L0492W L0492Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0492TermPos : ∀ x ∈ L0492Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0492Ctx) L0492W_le L0492W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0492Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0492Shape pshapes_len)
    L0492Shape hpos hfoldPS L0492Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0492Bank {x : Fin 6 → ℝ} (hx : x ∈ L0492Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0492TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0493 -/

def L0493Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0493Hi : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0493Cq : Fin 6 → QR := ![⟨(411017 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0493Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0493Cert : NLICert6 := mkRad2Cert L0493Lo L0493Hi L0493Cq L0493Wq

def L0493W : Fin 6 → PInt := rad2W L0493Cert

theorem L0493W_le : ∀ i, (L0493Cert.wq i).toQ ≤ (L0493W i).toQ := rad2W_le _

theorem L0493W_nonneg : ∀ i, 0 ≤ (L0493Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0493Wq i).toQ := by fin_cases i <;> norm_num [L0493Wq, QR.toQ]
  exact h

theorem L0493Shape : L0493Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0493Hlo : ∀ i, ((L0493Lo i).toQ : ℝ) ≤ ((L0493Cq i).toQ : ℝ) := by
  intro i
  have h : (L0493Lo i).toQ ≤ (L0493Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0493Hhi : ∀ i, ((L0493Cq i).toQ : ℝ) ≤ ((L0493Hi i).toQ : ℝ) := by
  intro i
  have h : (L0493Cq i).toQ ≤ (L0493Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0493Hwlo : ∀ i, ((L0493Cq i).toQ : ℝ) - ((L0493Lo i).toQ : ℝ) ≤ ((L0493Wq i).toQ : ℝ) := by
  intro i
  have h : (L0493Cq i).toQ - (L0493Lo i).toQ ≤ (L0493Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0493Hwhi : ∀ i, ((L0493Hi i).toQ : ℝ) - ((L0493Cq i).toQ : ℝ) ≤ ((L0493Wq i).toQ : ℝ) := by
  intro i
  have h : (L0493Hi i).toQ - (L0493Cq i).toQ ≤ (L0493Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0493Ctx : NLCtx L0493Cert :=
  mkCtx L0493Cert L0493Hlo L0493Hhi L0493Hwlo L0493Hwhi

/-- **The packed terminal accepts `L0493`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0493Term : pCheckTerm L0493W L0493Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0493TermPos : ∀ x ∈ L0493Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0493Ctx) L0493W_le L0493W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0493Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0493Shape pshapes_len)
    L0493Shape hpos hfoldPS L0493Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0493Bank {x : Fin 6 → ℝ} (hx : x ∈ L0493Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0493TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0494 -/

def L0494Lo : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0494Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0494Cq : Fin 6 → QR := ![⟨(414763 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0494Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0494Cert : NLICert6 := mkRad2Cert L0494Lo L0494Hi L0494Cq L0494Wq

def L0494W : Fin 6 → PInt := rad2W L0494Cert

theorem L0494W_le : ∀ i, (L0494Cert.wq i).toQ ≤ (L0494W i).toQ := rad2W_le _

theorem L0494W_nonneg : ∀ i, 0 ≤ (L0494Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0494Wq i).toQ := by fin_cases i <;> norm_num [L0494Wq, QR.toQ]
  exact h

theorem L0494Shape : L0494Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0494Hlo : ∀ i, ((L0494Lo i).toQ : ℝ) ≤ ((L0494Cq i).toQ : ℝ) := by
  intro i
  have h : (L0494Lo i).toQ ≤ (L0494Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0494Hhi : ∀ i, ((L0494Cq i).toQ : ℝ) ≤ ((L0494Hi i).toQ : ℝ) := by
  intro i
  have h : (L0494Cq i).toQ ≤ (L0494Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0494Hwlo : ∀ i, ((L0494Cq i).toQ : ℝ) - ((L0494Lo i).toQ : ℝ) ≤ ((L0494Wq i).toQ : ℝ) := by
  intro i
  have h : (L0494Cq i).toQ - (L0494Lo i).toQ ≤ (L0494Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0494Hwhi : ∀ i, ((L0494Hi i).toQ : ℝ) - ((L0494Cq i).toQ : ℝ) ≤ ((L0494Wq i).toQ : ℝ) := by
  intro i
  have h : (L0494Hi i).toQ - (L0494Cq i).toQ ≤ (L0494Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0494Ctx : NLCtx L0494Cert :=
  mkCtx L0494Cert L0494Hlo L0494Hhi L0494Hwlo L0494Hwhi

/-- **The packed terminal accepts `L0494`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0494Term : pCheckTerm L0494W L0494Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0494TermPos : ∀ x ∈ L0494Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0494Ctx) L0494W_le L0494W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0494Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0494Shape pshapes_len)
    L0494Shape hpos hfoldPS L0494Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0494Bank {x : Fin 6 → ℝ} (hx : x ∈ L0494Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0494TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0495 -/

def L0495Lo : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0495Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0495Cq : Fin 6 → QR := ![⟨(414763 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0495Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0495Cert : NLICert6 := mkRad2Cert L0495Lo L0495Hi L0495Cq L0495Wq

def L0495W : Fin 6 → PInt := rad2W L0495Cert

theorem L0495W_le : ∀ i, (L0495Cert.wq i).toQ ≤ (L0495W i).toQ := rad2W_le _

theorem L0495W_nonneg : ∀ i, 0 ≤ (L0495Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0495Wq i).toQ := by fin_cases i <;> norm_num [L0495Wq, QR.toQ]
  exact h

theorem L0495Shape : L0495Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0495Hlo : ∀ i, ((L0495Lo i).toQ : ℝ) ≤ ((L0495Cq i).toQ : ℝ) := by
  intro i
  have h : (L0495Lo i).toQ ≤ (L0495Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0495Hhi : ∀ i, ((L0495Cq i).toQ : ℝ) ≤ ((L0495Hi i).toQ : ℝ) := by
  intro i
  have h : (L0495Cq i).toQ ≤ (L0495Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0495Hwlo : ∀ i, ((L0495Cq i).toQ : ℝ) - ((L0495Lo i).toQ : ℝ) ≤ ((L0495Wq i).toQ : ℝ) := by
  intro i
  have h : (L0495Cq i).toQ - (L0495Lo i).toQ ≤ (L0495Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0495Hwhi : ∀ i, ((L0495Hi i).toQ : ℝ) - ((L0495Cq i).toQ : ℝ) ≤ ((L0495Wq i).toQ : ℝ) := by
  intro i
  have h : (L0495Hi i).toQ - (L0495Cq i).toQ ≤ (L0495Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0495Ctx : NLCtx L0495Cert :=
  mkCtx L0495Cert L0495Hlo L0495Hhi L0495Hwlo L0495Hwhi

/-- **The packed terminal accepts `L0495`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0495Term : pCheckTerm L0495W L0495Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0495TermPos : ∀ x ∈ L0495Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0495Ctx) L0495W_le L0495W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0495Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0495Shape pshapes_len)
    L0495Shape hpos hfoldPS L0495Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0495Bank {x : Fin 6 → ℝ} (hx : x ∈ L0495Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0495TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
