/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_033 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0528 -/

def L0528Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0528Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0528Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0528Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0528Cert : NLICert6 := mkRad2Cert L0528Lo L0528Hi L0528Cq L0528Wq

def L0528W : Fin 6 → PInt := rad2W L0528Cert

theorem L0528W_le : ∀ i, (L0528Cert.wq i).toQ ≤ (L0528W i).toQ := rad2W_le _

theorem L0528W_nonneg : ∀ i, 0 ≤ (L0528Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0528Wq i).toQ := by fin_cases i <;> norm_num [L0528Wq, QR.toQ]
  exact h

theorem L0528Shape : L0528Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0528Hlo : ∀ i, ((L0528Lo i).toQ : ℝ) ≤ ((L0528Cq i).toQ : ℝ) := by
  intro i
  have h : (L0528Lo i).toQ ≤ (L0528Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0528Hhi : ∀ i, ((L0528Cq i).toQ : ℝ) ≤ ((L0528Hi i).toQ : ℝ) := by
  intro i
  have h : (L0528Cq i).toQ ≤ (L0528Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0528Hwlo : ∀ i, ((L0528Cq i).toQ : ℝ) - ((L0528Lo i).toQ : ℝ) ≤ ((L0528Wq i).toQ : ℝ) := by
  intro i
  have h : (L0528Cq i).toQ - (L0528Lo i).toQ ≤ (L0528Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0528Hwhi : ∀ i, ((L0528Hi i).toQ : ℝ) - ((L0528Cq i).toQ : ℝ) ≤ ((L0528Wq i).toQ : ℝ) := by
  intro i
  have h : (L0528Hi i).toQ - (L0528Cq i).toQ ≤ (L0528Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0528Ctx : NLCtx L0528Cert :=
  mkCtx L0528Cert L0528Hlo L0528Hhi L0528Hwlo L0528Hwhi

/-- **The packed terminal accepts `L0528`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0528Term : pCheckTerm L0528W L0528Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0528TermPos : ∀ x ∈ L0528Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0528Ctx) L0528W_le L0528W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0528Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0528Shape pshapes_len)
    L0528Shape hpos hfoldPS L0528Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0528Bank {x : Fin 6 → ℝ} (hx : x ∈ L0528Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0528TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0529 -/

def L0529Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0529Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0529Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0529Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0529Cert : NLICert6 := mkRad2Cert L0529Lo L0529Hi L0529Cq L0529Wq

def L0529W : Fin 6 → PInt := rad2W L0529Cert

theorem L0529W_le : ∀ i, (L0529Cert.wq i).toQ ≤ (L0529W i).toQ := rad2W_le _

theorem L0529W_nonneg : ∀ i, 0 ≤ (L0529Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0529Wq i).toQ := by fin_cases i <;> norm_num [L0529Wq, QR.toQ]
  exact h

theorem L0529Shape : L0529Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0529Hlo : ∀ i, ((L0529Lo i).toQ : ℝ) ≤ ((L0529Cq i).toQ : ℝ) := by
  intro i
  have h : (L0529Lo i).toQ ≤ (L0529Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0529Hhi : ∀ i, ((L0529Cq i).toQ : ℝ) ≤ ((L0529Hi i).toQ : ℝ) := by
  intro i
  have h : (L0529Cq i).toQ ≤ (L0529Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0529Hwlo : ∀ i, ((L0529Cq i).toQ : ℝ) - ((L0529Lo i).toQ : ℝ) ≤ ((L0529Wq i).toQ : ℝ) := by
  intro i
  have h : (L0529Cq i).toQ - (L0529Lo i).toQ ≤ (L0529Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0529Hwhi : ∀ i, ((L0529Hi i).toQ : ℝ) - ((L0529Cq i).toQ : ℝ) ≤ ((L0529Wq i).toQ : ℝ) := by
  intro i
  have h : (L0529Hi i).toQ - (L0529Cq i).toQ ≤ (L0529Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0529Ctx : NLCtx L0529Cert :=
  mkCtx L0529Cert L0529Hlo L0529Hhi L0529Hwlo L0529Hwhi

/-- **The packed terminal accepts `L0529`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0529Term : pCheckTerm L0529W L0529Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0529TermPos : ∀ x ∈ L0529Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0529Ctx) L0529W_le L0529W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0529Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0529Shape pshapes_len)
    L0529Shape hpos hfoldPS L0529Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0529Bank {x : Fin 6 → ℝ} (hx : x ∈ L0529Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0529TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0530 -/

def L0530Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0530Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0530Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0530Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0530Cert : NLICert6 := mkRad2Cert L0530Lo L0530Hi L0530Cq L0530Wq

def L0530W : Fin 6 → PInt := rad2W L0530Cert

theorem L0530W_le : ∀ i, (L0530Cert.wq i).toQ ≤ (L0530W i).toQ := rad2W_le _

theorem L0530W_nonneg : ∀ i, 0 ≤ (L0530Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0530Wq i).toQ := by fin_cases i <;> norm_num [L0530Wq, QR.toQ]
  exact h

theorem L0530Shape : L0530Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0530Hlo : ∀ i, ((L0530Lo i).toQ : ℝ) ≤ ((L0530Cq i).toQ : ℝ) := by
  intro i
  have h : (L0530Lo i).toQ ≤ (L0530Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0530Hhi : ∀ i, ((L0530Cq i).toQ : ℝ) ≤ ((L0530Hi i).toQ : ℝ) := by
  intro i
  have h : (L0530Cq i).toQ ≤ (L0530Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0530Hwlo : ∀ i, ((L0530Cq i).toQ : ℝ) - ((L0530Lo i).toQ : ℝ) ≤ ((L0530Wq i).toQ : ℝ) := by
  intro i
  have h : (L0530Cq i).toQ - (L0530Lo i).toQ ≤ (L0530Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0530Hwhi : ∀ i, ((L0530Hi i).toQ : ℝ) - ((L0530Cq i).toQ : ℝ) ≤ ((L0530Wq i).toQ : ℝ) := by
  intro i
  have h : (L0530Hi i).toQ - (L0530Cq i).toQ ≤ (L0530Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0530Ctx : NLCtx L0530Cert :=
  mkCtx L0530Cert L0530Hlo L0530Hhi L0530Hwlo L0530Hwhi

/-- **The packed terminal accepts `L0530`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0530Term : pCheckTerm L0530W L0530Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0530TermPos : ∀ x ∈ L0530Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0530Ctx) L0530W_le L0530W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0530Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0530Shape pshapes_len)
    L0530Shape hpos hfoldPS L0530Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0530Bank {x : Fin 6 → ℝ} (hx : x ∈ L0530Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0530TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0531 -/

def L0531Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0531Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0531Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0531Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0531Cert : NLICert6 := mkRad2Cert L0531Lo L0531Hi L0531Cq L0531Wq

def L0531W : Fin 6 → PInt := rad2W L0531Cert

theorem L0531W_le : ∀ i, (L0531Cert.wq i).toQ ≤ (L0531W i).toQ := rad2W_le _

theorem L0531W_nonneg : ∀ i, 0 ≤ (L0531Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0531Wq i).toQ := by fin_cases i <;> norm_num [L0531Wq, QR.toQ]
  exact h

theorem L0531Shape : L0531Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0531Hlo : ∀ i, ((L0531Lo i).toQ : ℝ) ≤ ((L0531Cq i).toQ : ℝ) := by
  intro i
  have h : (L0531Lo i).toQ ≤ (L0531Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0531Hhi : ∀ i, ((L0531Cq i).toQ : ℝ) ≤ ((L0531Hi i).toQ : ℝ) := by
  intro i
  have h : (L0531Cq i).toQ ≤ (L0531Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0531Hwlo : ∀ i, ((L0531Cq i).toQ : ℝ) - ((L0531Lo i).toQ : ℝ) ≤ ((L0531Wq i).toQ : ℝ) := by
  intro i
  have h : (L0531Cq i).toQ - (L0531Lo i).toQ ≤ (L0531Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0531Hwhi : ∀ i, ((L0531Hi i).toQ : ℝ) - ((L0531Cq i).toQ : ℝ) ≤ ((L0531Wq i).toQ : ℝ) := by
  intro i
  have h : (L0531Hi i).toQ - (L0531Cq i).toQ ≤ (L0531Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0531Ctx : NLCtx L0531Cert :=
  mkCtx L0531Cert L0531Hlo L0531Hhi L0531Hwlo L0531Hwhi

/-- **The packed terminal accepts `L0531`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0531Term : pCheckTerm L0531W L0531Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0531TermPos : ∀ x ∈ L0531Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0531Ctx) L0531W_le L0531W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0531Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0531Shape pshapes_len)
    L0531Shape hpos hfoldPS L0531Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0531Bank {x : Fin 6 → ℝ} (hx : x ∈ L0531Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0531TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0532 -/

def L0532Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0532Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0532Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0532Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0532Cert : NLICert6 := mkRad2Cert L0532Lo L0532Hi L0532Cq L0532Wq

def L0532W : Fin 6 → PInt := rad2W L0532Cert

theorem L0532W_le : ∀ i, (L0532Cert.wq i).toQ ≤ (L0532W i).toQ := rad2W_le _

theorem L0532W_nonneg : ∀ i, 0 ≤ (L0532Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0532Wq i).toQ := by fin_cases i <;> norm_num [L0532Wq, QR.toQ]
  exact h

theorem L0532Shape : L0532Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0532Hlo : ∀ i, ((L0532Lo i).toQ : ℝ) ≤ ((L0532Cq i).toQ : ℝ) := by
  intro i
  have h : (L0532Lo i).toQ ≤ (L0532Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0532Hhi : ∀ i, ((L0532Cq i).toQ : ℝ) ≤ ((L0532Hi i).toQ : ℝ) := by
  intro i
  have h : (L0532Cq i).toQ ≤ (L0532Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0532Hwlo : ∀ i, ((L0532Cq i).toQ : ℝ) - ((L0532Lo i).toQ : ℝ) ≤ ((L0532Wq i).toQ : ℝ) := by
  intro i
  have h : (L0532Cq i).toQ - (L0532Lo i).toQ ≤ (L0532Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0532Hwhi : ∀ i, ((L0532Hi i).toQ : ℝ) - ((L0532Cq i).toQ : ℝ) ≤ ((L0532Wq i).toQ : ℝ) := by
  intro i
  have h : (L0532Hi i).toQ - (L0532Cq i).toQ ≤ (L0532Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0532Ctx : NLCtx L0532Cert :=
  mkCtx L0532Cert L0532Hlo L0532Hhi L0532Hwlo L0532Hwhi

/-- **The packed terminal accepts `L0532`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0532Term : pCheckTerm L0532W L0532Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0532TermPos : ∀ x ∈ L0532Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0532Ctx) L0532W_le L0532W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0532Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0532Shape pshapes_len)
    L0532Shape hpos hfoldPS L0532Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0532Bank {x : Fin 6 → ℝ} (hx : x ∈ L0532Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0532TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0533 -/

def L0533Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0533Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0533Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0533Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0533Cert : NLICert6 := mkRad2Cert L0533Lo L0533Hi L0533Cq L0533Wq

def L0533W : Fin 6 → PInt := rad2W L0533Cert

theorem L0533W_le : ∀ i, (L0533Cert.wq i).toQ ≤ (L0533W i).toQ := rad2W_le _

theorem L0533W_nonneg : ∀ i, 0 ≤ (L0533Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0533Wq i).toQ := by fin_cases i <;> norm_num [L0533Wq, QR.toQ]
  exact h

theorem L0533Shape : L0533Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0533Hlo : ∀ i, ((L0533Lo i).toQ : ℝ) ≤ ((L0533Cq i).toQ : ℝ) := by
  intro i
  have h : (L0533Lo i).toQ ≤ (L0533Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0533Hhi : ∀ i, ((L0533Cq i).toQ : ℝ) ≤ ((L0533Hi i).toQ : ℝ) := by
  intro i
  have h : (L0533Cq i).toQ ≤ (L0533Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0533Hwlo : ∀ i, ((L0533Cq i).toQ : ℝ) - ((L0533Lo i).toQ : ℝ) ≤ ((L0533Wq i).toQ : ℝ) := by
  intro i
  have h : (L0533Cq i).toQ - (L0533Lo i).toQ ≤ (L0533Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0533Hwhi : ∀ i, ((L0533Hi i).toQ : ℝ) - ((L0533Cq i).toQ : ℝ) ≤ ((L0533Wq i).toQ : ℝ) := by
  intro i
  have h : (L0533Hi i).toQ - (L0533Cq i).toQ ≤ (L0533Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0533Ctx : NLCtx L0533Cert :=
  mkCtx L0533Cert L0533Hlo L0533Hhi L0533Hwlo L0533Hwhi

/-- **The packed terminal accepts `L0533`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0533Term : pCheckTerm L0533W L0533Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0533TermPos : ∀ x ∈ L0533Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0533Ctx) L0533W_le L0533W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0533Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0533Shape pshapes_len)
    L0533Shape hpos hfoldPS L0533Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0533Bank {x : Fin 6 → ℝ} (hx : x ∈ L0533Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0533TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0534 -/

def L0534Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0534Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0534Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0534Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0534Cert : NLICert6 := mkRad2Cert L0534Lo L0534Hi L0534Cq L0534Wq

def L0534W : Fin 6 → PInt := rad2W L0534Cert

theorem L0534W_le : ∀ i, (L0534Cert.wq i).toQ ≤ (L0534W i).toQ := rad2W_le _

theorem L0534W_nonneg : ∀ i, 0 ≤ (L0534Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0534Wq i).toQ := by fin_cases i <;> norm_num [L0534Wq, QR.toQ]
  exact h

theorem L0534Shape : L0534Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0534Hlo : ∀ i, ((L0534Lo i).toQ : ℝ) ≤ ((L0534Cq i).toQ : ℝ) := by
  intro i
  have h : (L0534Lo i).toQ ≤ (L0534Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0534Hhi : ∀ i, ((L0534Cq i).toQ : ℝ) ≤ ((L0534Hi i).toQ : ℝ) := by
  intro i
  have h : (L0534Cq i).toQ ≤ (L0534Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0534Hwlo : ∀ i, ((L0534Cq i).toQ : ℝ) - ((L0534Lo i).toQ : ℝ) ≤ ((L0534Wq i).toQ : ℝ) := by
  intro i
  have h : (L0534Cq i).toQ - (L0534Lo i).toQ ≤ (L0534Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0534Hwhi : ∀ i, ((L0534Hi i).toQ : ℝ) - ((L0534Cq i).toQ : ℝ) ≤ ((L0534Wq i).toQ : ℝ) := by
  intro i
  have h : (L0534Hi i).toQ - (L0534Cq i).toQ ≤ (L0534Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0534Ctx : NLCtx L0534Cert :=
  mkCtx L0534Cert L0534Hlo L0534Hhi L0534Hwlo L0534Hwhi

/-- **The packed terminal accepts `L0534`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0534Term : pCheckTerm L0534W L0534Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0534TermPos : ∀ x ∈ L0534Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0534Ctx) L0534W_le L0534W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0534Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0534Shape pshapes_len)
    L0534Shape hpos hfoldPS L0534Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0534Bank {x : Fin 6 → ℝ} (hx : x ∈ L0534Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0534TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0535 -/

def L0535Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0535Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0535Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0535Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0535Cert : NLICert6 := mkRad2Cert L0535Lo L0535Hi L0535Cq L0535Wq

def L0535W : Fin 6 → PInt := rad2W L0535Cert

theorem L0535W_le : ∀ i, (L0535Cert.wq i).toQ ≤ (L0535W i).toQ := rad2W_le _

theorem L0535W_nonneg : ∀ i, 0 ≤ (L0535Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0535Wq i).toQ := by fin_cases i <;> norm_num [L0535Wq, QR.toQ]
  exact h

theorem L0535Shape : L0535Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0535Hlo : ∀ i, ((L0535Lo i).toQ : ℝ) ≤ ((L0535Cq i).toQ : ℝ) := by
  intro i
  have h : (L0535Lo i).toQ ≤ (L0535Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0535Hhi : ∀ i, ((L0535Cq i).toQ : ℝ) ≤ ((L0535Hi i).toQ : ℝ) := by
  intro i
  have h : (L0535Cq i).toQ ≤ (L0535Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0535Hwlo : ∀ i, ((L0535Cq i).toQ : ℝ) - ((L0535Lo i).toQ : ℝ) ≤ ((L0535Wq i).toQ : ℝ) := by
  intro i
  have h : (L0535Cq i).toQ - (L0535Lo i).toQ ≤ (L0535Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0535Hwhi : ∀ i, ((L0535Hi i).toQ : ℝ) - ((L0535Cq i).toQ : ℝ) ≤ ((L0535Wq i).toQ : ℝ) := by
  intro i
  have h : (L0535Hi i).toQ - (L0535Cq i).toQ ≤ (L0535Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0535Ctx : NLCtx L0535Cert :=
  mkCtx L0535Cert L0535Hlo L0535Hhi L0535Hwlo L0535Hwhi

/-- **The packed terminal accepts `L0535`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0535Term : pCheckTerm L0535W L0535Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0535TermPos : ∀ x ∈ L0535Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0535Ctx) L0535W_le L0535W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0535Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0535Shape pshapes_len)
    L0535Shape hpos hfoldPS L0535Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0535Bank {x : Fin 6 → ℝ} (hx : x ∈ L0535Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0535TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0536 -/

def L0536Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0536Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0536Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0536Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0536Cert : NLICert6 := mkRad2Cert L0536Lo L0536Hi L0536Cq L0536Wq

def L0536W : Fin 6 → PInt := rad2W L0536Cert

theorem L0536W_le : ∀ i, (L0536Cert.wq i).toQ ≤ (L0536W i).toQ := rad2W_le _

theorem L0536W_nonneg : ∀ i, 0 ≤ (L0536Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0536Wq i).toQ := by fin_cases i <;> norm_num [L0536Wq, QR.toQ]
  exact h

theorem L0536Shape : L0536Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0536Hlo : ∀ i, ((L0536Lo i).toQ : ℝ) ≤ ((L0536Cq i).toQ : ℝ) := by
  intro i
  have h : (L0536Lo i).toQ ≤ (L0536Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0536Hhi : ∀ i, ((L0536Cq i).toQ : ℝ) ≤ ((L0536Hi i).toQ : ℝ) := by
  intro i
  have h : (L0536Cq i).toQ ≤ (L0536Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0536Hwlo : ∀ i, ((L0536Cq i).toQ : ℝ) - ((L0536Lo i).toQ : ℝ) ≤ ((L0536Wq i).toQ : ℝ) := by
  intro i
  have h : (L0536Cq i).toQ - (L0536Lo i).toQ ≤ (L0536Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0536Hwhi : ∀ i, ((L0536Hi i).toQ : ℝ) - ((L0536Cq i).toQ : ℝ) ≤ ((L0536Wq i).toQ : ℝ) := by
  intro i
  have h : (L0536Hi i).toQ - (L0536Cq i).toQ ≤ (L0536Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0536Ctx : NLCtx L0536Cert :=
  mkCtx L0536Cert L0536Hlo L0536Hhi L0536Hwlo L0536Hwhi

/-- **The packed terminal accepts `L0536`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0536Term : pCheckTerm L0536W L0536Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0536TermPos : ∀ x ∈ L0536Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0536Ctx) L0536W_le L0536W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0536Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0536Shape pshapes_len)
    L0536Shape hpos hfoldPS L0536Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0536Bank {x : Fin 6 → ℝ} (hx : x ∈ L0536Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0536TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0537 -/

def L0537Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0537Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0537Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0537Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0537Cert : NLICert6 := mkRad2Cert L0537Lo L0537Hi L0537Cq L0537Wq

def L0537W : Fin 6 → PInt := rad2W L0537Cert

theorem L0537W_le : ∀ i, (L0537Cert.wq i).toQ ≤ (L0537W i).toQ := rad2W_le _

theorem L0537W_nonneg : ∀ i, 0 ≤ (L0537Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0537Wq i).toQ := by fin_cases i <;> norm_num [L0537Wq, QR.toQ]
  exact h

theorem L0537Shape : L0537Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0537Hlo : ∀ i, ((L0537Lo i).toQ : ℝ) ≤ ((L0537Cq i).toQ : ℝ) := by
  intro i
  have h : (L0537Lo i).toQ ≤ (L0537Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0537Hhi : ∀ i, ((L0537Cq i).toQ : ℝ) ≤ ((L0537Hi i).toQ : ℝ) := by
  intro i
  have h : (L0537Cq i).toQ ≤ (L0537Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0537Hwlo : ∀ i, ((L0537Cq i).toQ : ℝ) - ((L0537Lo i).toQ : ℝ) ≤ ((L0537Wq i).toQ : ℝ) := by
  intro i
  have h : (L0537Cq i).toQ - (L0537Lo i).toQ ≤ (L0537Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0537Hwhi : ∀ i, ((L0537Hi i).toQ : ℝ) - ((L0537Cq i).toQ : ℝ) ≤ ((L0537Wq i).toQ : ℝ) := by
  intro i
  have h : (L0537Hi i).toQ - (L0537Cq i).toQ ≤ (L0537Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0537Ctx : NLCtx L0537Cert :=
  mkCtx L0537Cert L0537Hlo L0537Hhi L0537Hwlo L0537Hwhi

/-- **The packed terminal accepts `L0537`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0537Term : pCheckTerm L0537W L0537Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0537TermPos : ∀ x ∈ L0537Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0537Ctx) L0537W_le L0537W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0537Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0537Shape pshapes_len)
    L0537Shape hpos hfoldPS L0537Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0537Bank {x : Fin 6 → ℝ} (hx : x ∈ L0537Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0537TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0538 -/

def L0538Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0538Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0538Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0538Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0538Cert : NLICert6 := mkRad2Cert L0538Lo L0538Hi L0538Cq L0538Wq

def L0538W : Fin 6 → PInt := rad2W L0538Cert

theorem L0538W_le : ∀ i, (L0538Cert.wq i).toQ ≤ (L0538W i).toQ := rad2W_le _

theorem L0538W_nonneg : ∀ i, 0 ≤ (L0538Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0538Wq i).toQ := by fin_cases i <;> norm_num [L0538Wq, QR.toQ]
  exact h

theorem L0538Shape : L0538Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0538Hlo : ∀ i, ((L0538Lo i).toQ : ℝ) ≤ ((L0538Cq i).toQ : ℝ) := by
  intro i
  have h : (L0538Lo i).toQ ≤ (L0538Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0538Hhi : ∀ i, ((L0538Cq i).toQ : ℝ) ≤ ((L0538Hi i).toQ : ℝ) := by
  intro i
  have h : (L0538Cq i).toQ ≤ (L0538Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0538Hwlo : ∀ i, ((L0538Cq i).toQ : ℝ) - ((L0538Lo i).toQ : ℝ) ≤ ((L0538Wq i).toQ : ℝ) := by
  intro i
  have h : (L0538Cq i).toQ - (L0538Lo i).toQ ≤ (L0538Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0538Hwhi : ∀ i, ((L0538Hi i).toQ : ℝ) - ((L0538Cq i).toQ : ℝ) ≤ ((L0538Wq i).toQ : ℝ) := by
  intro i
  have h : (L0538Hi i).toQ - (L0538Cq i).toQ ≤ (L0538Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0538Ctx : NLCtx L0538Cert :=
  mkCtx L0538Cert L0538Hlo L0538Hhi L0538Hwlo L0538Hwhi

/-- **The packed terminal accepts `L0538`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0538Term : pCheckTerm L0538W L0538Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0538TermPos : ∀ x ∈ L0538Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0538Ctx) L0538W_le L0538W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0538Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0538Shape pshapes_len)
    L0538Shape hpos hfoldPS L0538Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0538Bank {x : Fin 6 → ℝ} (hx : x ∈ L0538Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0538TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0539 -/

def L0539Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0539Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0539Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0539Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0539Cert : NLICert6 := mkRad2Cert L0539Lo L0539Hi L0539Cq L0539Wq

def L0539W : Fin 6 → PInt := rad2W L0539Cert

theorem L0539W_le : ∀ i, (L0539Cert.wq i).toQ ≤ (L0539W i).toQ := rad2W_le _

theorem L0539W_nonneg : ∀ i, 0 ≤ (L0539Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0539Wq i).toQ := by fin_cases i <;> norm_num [L0539Wq, QR.toQ]
  exact h

theorem L0539Shape : L0539Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0539Hlo : ∀ i, ((L0539Lo i).toQ : ℝ) ≤ ((L0539Cq i).toQ : ℝ) := by
  intro i
  have h : (L0539Lo i).toQ ≤ (L0539Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0539Hhi : ∀ i, ((L0539Cq i).toQ : ℝ) ≤ ((L0539Hi i).toQ : ℝ) := by
  intro i
  have h : (L0539Cq i).toQ ≤ (L0539Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0539Hwlo : ∀ i, ((L0539Cq i).toQ : ℝ) - ((L0539Lo i).toQ : ℝ) ≤ ((L0539Wq i).toQ : ℝ) := by
  intro i
  have h : (L0539Cq i).toQ - (L0539Lo i).toQ ≤ (L0539Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0539Hwhi : ∀ i, ((L0539Hi i).toQ : ℝ) - ((L0539Cq i).toQ : ℝ) ≤ ((L0539Wq i).toQ : ℝ) := by
  intro i
  have h : (L0539Hi i).toQ - (L0539Cq i).toQ ≤ (L0539Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0539Ctx : NLCtx L0539Cert :=
  mkCtx L0539Cert L0539Hlo L0539Hhi L0539Hwlo L0539Hwhi

/-- **The packed terminal accepts `L0539`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0539Term : pCheckTerm L0539W L0539Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0539TermPos : ∀ x ∈ L0539Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0539Ctx) L0539W_le L0539W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0539Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0539Shape pshapes_len)
    L0539Shape hpos hfoldPS L0539Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0539Bank {x : Fin 6 → ℝ} (hx : x ∈ L0539Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0539TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0540 -/

def L0540Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0540Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0540Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0540Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0540Cert : NLICert6 := mkRad2Cert L0540Lo L0540Hi L0540Cq L0540Wq

def L0540W : Fin 6 → PInt := rad2W L0540Cert

theorem L0540W_le : ∀ i, (L0540Cert.wq i).toQ ≤ (L0540W i).toQ := rad2W_le _

theorem L0540W_nonneg : ∀ i, 0 ≤ (L0540Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0540Wq i).toQ := by fin_cases i <;> norm_num [L0540Wq, QR.toQ]
  exact h

theorem L0540Shape : L0540Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0540Hlo : ∀ i, ((L0540Lo i).toQ : ℝ) ≤ ((L0540Cq i).toQ : ℝ) := by
  intro i
  have h : (L0540Lo i).toQ ≤ (L0540Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0540Hhi : ∀ i, ((L0540Cq i).toQ : ℝ) ≤ ((L0540Hi i).toQ : ℝ) := by
  intro i
  have h : (L0540Cq i).toQ ≤ (L0540Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0540Hwlo : ∀ i, ((L0540Cq i).toQ : ℝ) - ((L0540Lo i).toQ : ℝ) ≤ ((L0540Wq i).toQ : ℝ) := by
  intro i
  have h : (L0540Cq i).toQ - (L0540Lo i).toQ ≤ (L0540Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0540Hwhi : ∀ i, ((L0540Hi i).toQ : ℝ) - ((L0540Cq i).toQ : ℝ) ≤ ((L0540Wq i).toQ : ℝ) := by
  intro i
  have h : (L0540Hi i).toQ - (L0540Cq i).toQ ≤ (L0540Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0540Ctx : NLCtx L0540Cert :=
  mkCtx L0540Cert L0540Hlo L0540Hhi L0540Hwlo L0540Hwhi

/-- **The packed terminal accepts `L0540`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0540Term : pCheckTerm L0540W L0540Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0540TermPos : ∀ x ∈ L0540Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0540Ctx) L0540W_le L0540W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0540Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0540Shape pshapes_len)
    L0540Shape hpos hfoldPS L0540Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0540Bank {x : Fin 6 → ℝ} (hx : x ∈ L0540Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0540TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0541 -/

def L0541Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0541Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0541Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0541Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0541Cert : NLICert6 := mkRad2Cert L0541Lo L0541Hi L0541Cq L0541Wq

def L0541W : Fin 6 → PInt := rad2W L0541Cert

theorem L0541W_le : ∀ i, (L0541Cert.wq i).toQ ≤ (L0541W i).toQ := rad2W_le _

theorem L0541W_nonneg : ∀ i, 0 ≤ (L0541Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0541Wq i).toQ := by fin_cases i <;> norm_num [L0541Wq, QR.toQ]
  exact h

theorem L0541Shape : L0541Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0541Hlo : ∀ i, ((L0541Lo i).toQ : ℝ) ≤ ((L0541Cq i).toQ : ℝ) := by
  intro i
  have h : (L0541Lo i).toQ ≤ (L0541Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0541Hhi : ∀ i, ((L0541Cq i).toQ : ℝ) ≤ ((L0541Hi i).toQ : ℝ) := by
  intro i
  have h : (L0541Cq i).toQ ≤ (L0541Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0541Hwlo : ∀ i, ((L0541Cq i).toQ : ℝ) - ((L0541Lo i).toQ : ℝ) ≤ ((L0541Wq i).toQ : ℝ) := by
  intro i
  have h : (L0541Cq i).toQ - (L0541Lo i).toQ ≤ (L0541Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0541Hwhi : ∀ i, ((L0541Hi i).toQ : ℝ) - ((L0541Cq i).toQ : ℝ) ≤ ((L0541Wq i).toQ : ℝ) := by
  intro i
  have h : (L0541Hi i).toQ - (L0541Cq i).toQ ≤ (L0541Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0541Ctx : NLCtx L0541Cert :=
  mkCtx L0541Cert L0541Hlo L0541Hhi L0541Hwlo L0541Hwhi

/-- **The packed terminal accepts `L0541`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0541Term : pCheckTerm L0541W L0541Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0541TermPos : ∀ x ∈ L0541Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0541Ctx) L0541W_le L0541W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0541Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0541Shape pshapes_len)
    L0541Shape hpos hfoldPS L0541Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0541Bank {x : Fin 6 → ℝ} (hx : x ∈ L0541Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0541TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0542 -/

def L0542Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0542Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0542Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0542Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0542Cert : NLICert6 := mkRad2Cert L0542Lo L0542Hi L0542Cq L0542Wq

def L0542W : Fin 6 → PInt := rad2W L0542Cert

theorem L0542W_le : ∀ i, (L0542Cert.wq i).toQ ≤ (L0542W i).toQ := rad2W_le _

theorem L0542W_nonneg : ∀ i, 0 ≤ (L0542Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0542Wq i).toQ := by fin_cases i <;> norm_num [L0542Wq, QR.toQ]
  exact h

theorem L0542Shape : L0542Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0542Hlo : ∀ i, ((L0542Lo i).toQ : ℝ) ≤ ((L0542Cq i).toQ : ℝ) := by
  intro i
  have h : (L0542Lo i).toQ ≤ (L0542Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0542Hhi : ∀ i, ((L0542Cq i).toQ : ℝ) ≤ ((L0542Hi i).toQ : ℝ) := by
  intro i
  have h : (L0542Cq i).toQ ≤ (L0542Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0542Hwlo : ∀ i, ((L0542Cq i).toQ : ℝ) - ((L0542Lo i).toQ : ℝ) ≤ ((L0542Wq i).toQ : ℝ) := by
  intro i
  have h : (L0542Cq i).toQ - (L0542Lo i).toQ ≤ (L0542Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0542Hwhi : ∀ i, ((L0542Hi i).toQ : ℝ) - ((L0542Cq i).toQ : ℝ) ≤ ((L0542Wq i).toQ : ℝ) := by
  intro i
  have h : (L0542Hi i).toQ - (L0542Cq i).toQ ≤ (L0542Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0542Ctx : NLCtx L0542Cert :=
  mkCtx L0542Cert L0542Hlo L0542Hhi L0542Hwlo L0542Hwhi

/-- **The packed terminal accepts `L0542`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0542Term : pCheckTerm L0542W L0542Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0542TermPos : ∀ x ∈ L0542Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0542Ctx) L0542W_le L0542W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0542Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0542Shape pshapes_len)
    L0542Shape hpos hfoldPS L0542Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0542Bank {x : Fin 6 → ℝ} (hx : x ∈ L0542Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0542TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0543 -/

def L0543Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0543Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0543Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0543Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0543Cert : NLICert6 := mkRad2Cert L0543Lo L0543Hi L0543Cq L0543Wq

def L0543W : Fin 6 → PInt := rad2W L0543Cert

theorem L0543W_le : ∀ i, (L0543Cert.wq i).toQ ≤ (L0543W i).toQ := rad2W_le _

theorem L0543W_nonneg : ∀ i, 0 ≤ (L0543Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0543Wq i).toQ := by fin_cases i <;> norm_num [L0543Wq, QR.toQ]
  exact h

theorem L0543Shape : L0543Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0543Hlo : ∀ i, ((L0543Lo i).toQ : ℝ) ≤ ((L0543Cq i).toQ : ℝ) := by
  intro i
  have h : (L0543Lo i).toQ ≤ (L0543Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0543Hhi : ∀ i, ((L0543Cq i).toQ : ℝ) ≤ ((L0543Hi i).toQ : ℝ) := by
  intro i
  have h : (L0543Cq i).toQ ≤ (L0543Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0543Hwlo : ∀ i, ((L0543Cq i).toQ : ℝ) - ((L0543Lo i).toQ : ℝ) ≤ ((L0543Wq i).toQ : ℝ) := by
  intro i
  have h : (L0543Cq i).toQ - (L0543Lo i).toQ ≤ (L0543Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0543Hwhi : ∀ i, ((L0543Hi i).toQ : ℝ) - ((L0543Cq i).toQ : ℝ) ≤ ((L0543Wq i).toQ : ℝ) := by
  intro i
  have h : (L0543Hi i).toQ - (L0543Cq i).toQ ≤ (L0543Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0543Ctx : NLCtx L0543Cert :=
  mkCtx L0543Cert L0543Hlo L0543Hhi L0543Hwlo L0543Hwhi

/-- **The packed terminal accepts `L0543`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0543Term : pCheckTerm L0543W L0543Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0543TermPos : ∀ x ∈ L0543Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0543Ctx) L0543W_le L0543W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0543Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0543Shape pshapes_len)
    L0543Shape hpos hfoldPS L0543Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0543Bank {x : Fin 6 → ℝ} (hx : x ∈ L0543Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0543TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
