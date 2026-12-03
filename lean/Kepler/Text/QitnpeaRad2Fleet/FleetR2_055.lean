/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_055 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0880 -/

def L0880Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0880Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0880Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0880Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0880Cert : NLICert6 := mkRad2Cert L0880Lo L0880Hi L0880Cq L0880Wq

def L0880W : Fin 6 → PInt := rad2W L0880Cert

theorem L0880W_le : ∀ i, (L0880Cert.wq i).toQ ≤ (L0880W i).toQ := rad2W_le _

theorem L0880W_nonneg : ∀ i, 0 ≤ (L0880Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0880Wq i).toQ := by fin_cases i <;> norm_num [L0880Wq, QR.toQ]
  exact h

theorem L0880Shape : L0880Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0880Hlo : ∀ i, ((L0880Lo i).toQ : ℝ) ≤ ((L0880Cq i).toQ : ℝ) := by
  intro i
  have h : (L0880Lo i).toQ ≤ (L0880Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0880Hhi : ∀ i, ((L0880Cq i).toQ : ℝ) ≤ ((L0880Hi i).toQ : ℝ) := by
  intro i
  have h : (L0880Cq i).toQ ≤ (L0880Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0880Hwlo : ∀ i, ((L0880Cq i).toQ : ℝ) - ((L0880Lo i).toQ : ℝ) ≤ ((L0880Wq i).toQ : ℝ) := by
  intro i
  have h : (L0880Cq i).toQ - (L0880Lo i).toQ ≤ (L0880Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0880Hwhi : ∀ i, ((L0880Hi i).toQ : ℝ) - ((L0880Cq i).toQ : ℝ) ≤ ((L0880Wq i).toQ : ℝ) := by
  intro i
  have h : (L0880Hi i).toQ - (L0880Cq i).toQ ≤ (L0880Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0880Ctx : NLCtx L0880Cert :=
  mkCtx L0880Cert L0880Hlo L0880Hhi L0880Hwlo L0880Hwhi

/-- **The packed terminal accepts `L0880`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0880Term : pCheckTerm L0880W L0880Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0880TermPos : ∀ x ∈ L0880Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0880Ctx) L0880W_le L0880W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0880Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0880Shape pshapes_len)
    L0880Shape hpos hfoldPS L0880Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0880Bank {x : Fin 6 → ℝ} (hx : x ∈ L0880Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0880TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0881 -/

def L0881Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0881Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0881Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0881Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0881Cert : NLICert6 := mkRad2Cert L0881Lo L0881Hi L0881Cq L0881Wq

def L0881W : Fin 6 → PInt := rad2W L0881Cert

theorem L0881W_le : ∀ i, (L0881Cert.wq i).toQ ≤ (L0881W i).toQ := rad2W_le _

theorem L0881W_nonneg : ∀ i, 0 ≤ (L0881Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0881Wq i).toQ := by fin_cases i <;> norm_num [L0881Wq, QR.toQ]
  exact h

theorem L0881Shape : L0881Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0881Hlo : ∀ i, ((L0881Lo i).toQ : ℝ) ≤ ((L0881Cq i).toQ : ℝ) := by
  intro i
  have h : (L0881Lo i).toQ ≤ (L0881Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0881Hhi : ∀ i, ((L0881Cq i).toQ : ℝ) ≤ ((L0881Hi i).toQ : ℝ) := by
  intro i
  have h : (L0881Cq i).toQ ≤ (L0881Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0881Hwlo : ∀ i, ((L0881Cq i).toQ : ℝ) - ((L0881Lo i).toQ : ℝ) ≤ ((L0881Wq i).toQ : ℝ) := by
  intro i
  have h : (L0881Cq i).toQ - (L0881Lo i).toQ ≤ (L0881Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0881Hwhi : ∀ i, ((L0881Hi i).toQ : ℝ) - ((L0881Cq i).toQ : ℝ) ≤ ((L0881Wq i).toQ : ℝ) := by
  intro i
  have h : (L0881Hi i).toQ - (L0881Cq i).toQ ≤ (L0881Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0881Ctx : NLCtx L0881Cert :=
  mkCtx L0881Cert L0881Hlo L0881Hhi L0881Hwlo L0881Hwhi

/-- **The packed terminal accepts `L0881`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0881Term : pCheckTerm L0881W L0881Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0881TermPos : ∀ x ∈ L0881Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0881Ctx) L0881W_le L0881W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0881Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0881Shape pshapes_len)
    L0881Shape hpos hfoldPS L0881Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0881Bank {x : Fin 6 → ℝ} (hx : x ∈ L0881Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0881TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0882 -/

def L0882Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0882Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0882Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0882Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0882Cert : NLICert6 := mkRad2Cert L0882Lo L0882Hi L0882Cq L0882Wq

def L0882W : Fin 6 → PInt := rad2W L0882Cert

theorem L0882W_le : ∀ i, (L0882Cert.wq i).toQ ≤ (L0882W i).toQ := rad2W_le _

theorem L0882W_nonneg : ∀ i, 0 ≤ (L0882Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0882Wq i).toQ := by fin_cases i <;> norm_num [L0882Wq, QR.toQ]
  exact h

theorem L0882Shape : L0882Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0882Hlo : ∀ i, ((L0882Lo i).toQ : ℝ) ≤ ((L0882Cq i).toQ : ℝ) := by
  intro i
  have h : (L0882Lo i).toQ ≤ (L0882Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0882Hhi : ∀ i, ((L0882Cq i).toQ : ℝ) ≤ ((L0882Hi i).toQ : ℝ) := by
  intro i
  have h : (L0882Cq i).toQ ≤ (L0882Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0882Hwlo : ∀ i, ((L0882Cq i).toQ : ℝ) - ((L0882Lo i).toQ : ℝ) ≤ ((L0882Wq i).toQ : ℝ) := by
  intro i
  have h : (L0882Cq i).toQ - (L0882Lo i).toQ ≤ (L0882Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0882Hwhi : ∀ i, ((L0882Hi i).toQ : ℝ) - ((L0882Cq i).toQ : ℝ) ≤ ((L0882Wq i).toQ : ℝ) := by
  intro i
  have h : (L0882Hi i).toQ - (L0882Cq i).toQ ≤ (L0882Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0882Ctx : NLCtx L0882Cert :=
  mkCtx L0882Cert L0882Hlo L0882Hhi L0882Hwlo L0882Hwhi

/-- **The packed terminal accepts `L0882`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0882Term : pCheckTerm L0882W L0882Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0882TermPos : ∀ x ∈ L0882Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0882Ctx) L0882W_le L0882W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0882Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0882Shape pshapes_len)
    L0882Shape hpos hfoldPS L0882Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0882Bank {x : Fin 6 → ℝ} (hx : x ∈ L0882Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0882TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0883 -/

def L0883Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0883Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0883Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0883Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0883Cert : NLICert6 := mkRad2Cert L0883Lo L0883Hi L0883Cq L0883Wq

def L0883W : Fin 6 → PInt := rad2W L0883Cert

theorem L0883W_le : ∀ i, (L0883Cert.wq i).toQ ≤ (L0883W i).toQ := rad2W_le _

theorem L0883W_nonneg : ∀ i, 0 ≤ (L0883Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0883Wq i).toQ := by fin_cases i <;> norm_num [L0883Wq, QR.toQ]
  exact h

theorem L0883Shape : L0883Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0883Hlo : ∀ i, ((L0883Lo i).toQ : ℝ) ≤ ((L0883Cq i).toQ : ℝ) := by
  intro i
  have h : (L0883Lo i).toQ ≤ (L0883Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0883Hhi : ∀ i, ((L0883Cq i).toQ : ℝ) ≤ ((L0883Hi i).toQ : ℝ) := by
  intro i
  have h : (L0883Cq i).toQ ≤ (L0883Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0883Hwlo : ∀ i, ((L0883Cq i).toQ : ℝ) - ((L0883Lo i).toQ : ℝ) ≤ ((L0883Wq i).toQ : ℝ) := by
  intro i
  have h : (L0883Cq i).toQ - (L0883Lo i).toQ ≤ (L0883Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0883Hwhi : ∀ i, ((L0883Hi i).toQ : ℝ) - ((L0883Cq i).toQ : ℝ) ≤ ((L0883Wq i).toQ : ℝ) := by
  intro i
  have h : (L0883Hi i).toQ - (L0883Cq i).toQ ≤ (L0883Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0883Ctx : NLCtx L0883Cert :=
  mkCtx L0883Cert L0883Hlo L0883Hhi L0883Hwlo L0883Hwhi

/-- **The packed terminal accepts `L0883`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0883Term : pCheckTerm L0883W L0883Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0883TermPos : ∀ x ∈ L0883Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0883Ctx) L0883W_le L0883W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0883Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0883Shape pshapes_len)
    L0883Shape hpos hfoldPS L0883Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0883Bank {x : Fin 6 → ℝ} (hx : x ∈ L0883Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0883TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0884 -/

def L0884Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0884Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0884Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0884Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0884Cert : NLICert6 := mkRad2Cert L0884Lo L0884Hi L0884Cq L0884Wq

def L0884W : Fin 6 → PInt := rad2W L0884Cert

theorem L0884W_le : ∀ i, (L0884Cert.wq i).toQ ≤ (L0884W i).toQ := rad2W_le _

theorem L0884W_nonneg : ∀ i, 0 ≤ (L0884Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0884Wq i).toQ := by fin_cases i <;> norm_num [L0884Wq, QR.toQ]
  exact h

theorem L0884Shape : L0884Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0884Hlo : ∀ i, ((L0884Lo i).toQ : ℝ) ≤ ((L0884Cq i).toQ : ℝ) := by
  intro i
  have h : (L0884Lo i).toQ ≤ (L0884Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0884Hhi : ∀ i, ((L0884Cq i).toQ : ℝ) ≤ ((L0884Hi i).toQ : ℝ) := by
  intro i
  have h : (L0884Cq i).toQ ≤ (L0884Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0884Hwlo : ∀ i, ((L0884Cq i).toQ : ℝ) - ((L0884Lo i).toQ : ℝ) ≤ ((L0884Wq i).toQ : ℝ) := by
  intro i
  have h : (L0884Cq i).toQ - (L0884Lo i).toQ ≤ (L0884Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0884Hwhi : ∀ i, ((L0884Hi i).toQ : ℝ) - ((L0884Cq i).toQ : ℝ) ≤ ((L0884Wq i).toQ : ℝ) := by
  intro i
  have h : (L0884Hi i).toQ - (L0884Cq i).toQ ≤ (L0884Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0884Ctx : NLCtx L0884Cert :=
  mkCtx L0884Cert L0884Hlo L0884Hhi L0884Hwlo L0884Hwhi

/-- **The packed terminal accepts `L0884`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0884Term : pCheckTerm L0884W L0884Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0884TermPos : ∀ x ∈ L0884Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0884Ctx) L0884W_le L0884W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0884Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0884Shape pshapes_len)
    L0884Shape hpos hfoldPS L0884Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0884Bank {x : Fin 6 → ℝ} (hx : x ∈ L0884Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0884TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0885 -/

def L0885Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0885Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0885Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0885Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0885Cert : NLICert6 := mkRad2Cert L0885Lo L0885Hi L0885Cq L0885Wq

def L0885W : Fin 6 → PInt := rad2W L0885Cert

theorem L0885W_le : ∀ i, (L0885Cert.wq i).toQ ≤ (L0885W i).toQ := rad2W_le _

theorem L0885W_nonneg : ∀ i, 0 ≤ (L0885Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0885Wq i).toQ := by fin_cases i <;> norm_num [L0885Wq, QR.toQ]
  exact h

theorem L0885Shape : L0885Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0885Hlo : ∀ i, ((L0885Lo i).toQ : ℝ) ≤ ((L0885Cq i).toQ : ℝ) := by
  intro i
  have h : (L0885Lo i).toQ ≤ (L0885Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0885Hhi : ∀ i, ((L0885Cq i).toQ : ℝ) ≤ ((L0885Hi i).toQ : ℝ) := by
  intro i
  have h : (L0885Cq i).toQ ≤ (L0885Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0885Hwlo : ∀ i, ((L0885Cq i).toQ : ℝ) - ((L0885Lo i).toQ : ℝ) ≤ ((L0885Wq i).toQ : ℝ) := by
  intro i
  have h : (L0885Cq i).toQ - (L0885Lo i).toQ ≤ (L0885Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0885Hwhi : ∀ i, ((L0885Hi i).toQ : ℝ) - ((L0885Cq i).toQ : ℝ) ≤ ((L0885Wq i).toQ : ℝ) := by
  intro i
  have h : (L0885Hi i).toQ - (L0885Cq i).toQ ≤ (L0885Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0885Ctx : NLCtx L0885Cert :=
  mkCtx L0885Cert L0885Hlo L0885Hhi L0885Hwlo L0885Hwhi

/-- **The packed terminal accepts `L0885`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0885Term : pCheckTerm L0885W L0885Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0885TermPos : ∀ x ∈ L0885Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0885Ctx) L0885W_le L0885W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0885Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0885Shape pshapes_len)
    L0885Shape hpos hfoldPS L0885Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0885Bank {x : Fin 6 → ℝ} (hx : x ∈ L0885Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0885TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0886 -/

def L0886Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0886Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0886Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0886Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0886Cert : NLICert6 := mkRad2Cert L0886Lo L0886Hi L0886Cq L0886Wq

def L0886W : Fin 6 → PInt := rad2W L0886Cert

theorem L0886W_le : ∀ i, (L0886Cert.wq i).toQ ≤ (L0886W i).toQ := rad2W_le _

theorem L0886W_nonneg : ∀ i, 0 ≤ (L0886Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0886Wq i).toQ := by fin_cases i <;> norm_num [L0886Wq, QR.toQ]
  exact h

theorem L0886Shape : L0886Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0886Hlo : ∀ i, ((L0886Lo i).toQ : ℝ) ≤ ((L0886Cq i).toQ : ℝ) := by
  intro i
  have h : (L0886Lo i).toQ ≤ (L0886Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0886Hhi : ∀ i, ((L0886Cq i).toQ : ℝ) ≤ ((L0886Hi i).toQ : ℝ) := by
  intro i
  have h : (L0886Cq i).toQ ≤ (L0886Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0886Hwlo : ∀ i, ((L0886Cq i).toQ : ℝ) - ((L0886Lo i).toQ : ℝ) ≤ ((L0886Wq i).toQ : ℝ) := by
  intro i
  have h : (L0886Cq i).toQ - (L0886Lo i).toQ ≤ (L0886Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0886Hwhi : ∀ i, ((L0886Hi i).toQ : ℝ) - ((L0886Cq i).toQ : ℝ) ≤ ((L0886Wq i).toQ : ℝ) := by
  intro i
  have h : (L0886Hi i).toQ - (L0886Cq i).toQ ≤ (L0886Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0886Ctx : NLCtx L0886Cert :=
  mkCtx L0886Cert L0886Hlo L0886Hhi L0886Hwlo L0886Hwhi

/-- **The packed terminal accepts `L0886`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0886Term : pCheckTerm L0886W L0886Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0886TermPos : ∀ x ∈ L0886Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0886Ctx) L0886W_le L0886W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0886Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0886Shape pshapes_len)
    L0886Shape hpos hfoldPS L0886Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0886Bank {x : Fin 6 → ℝ} (hx : x ∈ L0886Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0886TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0887 -/

def L0887Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0887Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0887Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0887Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0887Cert : NLICert6 := mkRad2Cert L0887Lo L0887Hi L0887Cq L0887Wq

def L0887W : Fin 6 → PInt := rad2W L0887Cert

theorem L0887W_le : ∀ i, (L0887Cert.wq i).toQ ≤ (L0887W i).toQ := rad2W_le _

theorem L0887W_nonneg : ∀ i, 0 ≤ (L0887Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0887Wq i).toQ := by fin_cases i <;> norm_num [L0887Wq, QR.toQ]
  exact h

theorem L0887Shape : L0887Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0887Hlo : ∀ i, ((L0887Lo i).toQ : ℝ) ≤ ((L0887Cq i).toQ : ℝ) := by
  intro i
  have h : (L0887Lo i).toQ ≤ (L0887Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0887Hhi : ∀ i, ((L0887Cq i).toQ : ℝ) ≤ ((L0887Hi i).toQ : ℝ) := by
  intro i
  have h : (L0887Cq i).toQ ≤ (L0887Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0887Hwlo : ∀ i, ((L0887Cq i).toQ : ℝ) - ((L0887Lo i).toQ : ℝ) ≤ ((L0887Wq i).toQ : ℝ) := by
  intro i
  have h : (L0887Cq i).toQ - (L0887Lo i).toQ ≤ (L0887Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0887Hwhi : ∀ i, ((L0887Hi i).toQ : ℝ) - ((L0887Cq i).toQ : ℝ) ≤ ((L0887Wq i).toQ : ℝ) := by
  intro i
  have h : (L0887Hi i).toQ - (L0887Cq i).toQ ≤ (L0887Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0887Ctx : NLCtx L0887Cert :=
  mkCtx L0887Cert L0887Hlo L0887Hhi L0887Hwlo L0887Hwhi

/-- **The packed terminal accepts `L0887`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0887Term : pCheckTerm L0887W L0887Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0887TermPos : ∀ x ∈ L0887Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0887Ctx) L0887W_le L0887W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0887Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0887Shape pshapes_len)
    L0887Shape hpos hfoldPS L0887Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0887Bank {x : Fin 6 → ℝ} (hx : x ∈ L0887Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0887TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0888 -/

def L0888Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0888Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0888Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0888Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0888Cert : NLICert6 := mkRad2Cert L0888Lo L0888Hi L0888Cq L0888Wq

def L0888W : Fin 6 → PInt := rad2W L0888Cert

theorem L0888W_le : ∀ i, (L0888Cert.wq i).toQ ≤ (L0888W i).toQ := rad2W_le _

theorem L0888W_nonneg : ∀ i, 0 ≤ (L0888Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0888Wq i).toQ := by fin_cases i <;> norm_num [L0888Wq, QR.toQ]
  exact h

theorem L0888Shape : L0888Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0888Hlo : ∀ i, ((L0888Lo i).toQ : ℝ) ≤ ((L0888Cq i).toQ : ℝ) := by
  intro i
  have h : (L0888Lo i).toQ ≤ (L0888Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0888Hhi : ∀ i, ((L0888Cq i).toQ : ℝ) ≤ ((L0888Hi i).toQ : ℝ) := by
  intro i
  have h : (L0888Cq i).toQ ≤ (L0888Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0888Hwlo : ∀ i, ((L0888Cq i).toQ : ℝ) - ((L0888Lo i).toQ : ℝ) ≤ ((L0888Wq i).toQ : ℝ) := by
  intro i
  have h : (L0888Cq i).toQ - (L0888Lo i).toQ ≤ (L0888Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0888Hwhi : ∀ i, ((L0888Hi i).toQ : ℝ) - ((L0888Cq i).toQ : ℝ) ≤ ((L0888Wq i).toQ : ℝ) := by
  intro i
  have h : (L0888Hi i).toQ - (L0888Cq i).toQ ≤ (L0888Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0888Ctx : NLCtx L0888Cert :=
  mkCtx L0888Cert L0888Hlo L0888Hhi L0888Hwlo L0888Hwhi

/-- **The packed terminal accepts `L0888`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0888Term : pCheckTerm L0888W L0888Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0888TermPos : ∀ x ∈ L0888Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0888Ctx) L0888W_le L0888W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0888Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0888Shape pshapes_len)
    L0888Shape hpos hfoldPS L0888Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0888Bank {x : Fin 6 → ℝ} (hx : x ∈ L0888Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0888TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0889 -/

def L0889Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0889Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0889Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0889Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0889Cert : NLICert6 := mkRad2Cert L0889Lo L0889Hi L0889Cq L0889Wq

def L0889W : Fin 6 → PInt := rad2W L0889Cert

theorem L0889W_le : ∀ i, (L0889Cert.wq i).toQ ≤ (L0889W i).toQ := rad2W_le _

theorem L0889W_nonneg : ∀ i, 0 ≤ (L0889Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0889Wq i).toQ := by fin_cases i <;> norm_num [L0889Wq, QR.toQ]
  exact h

theorem L0889Shape : L0889Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0889Hlo : ∀ i, ((L0889Lo i).toQ : ℝ) ≤ ((L0889Cq i).toQ : ℝ) := by
  intro i
  have h : (L0889Lo i).toQ ≤ (L0889Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0889Hhi : ∀ i, ((L0889Cq i).toQ : ℝ) ≤ ((L0889Hi i).toQ : ℝ) := by
  intro i
  have h : (L0889Cq i).toQ ≤ (L0889Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0889Hwlo : ∀ i, ((L0889Cq i).toQ : ℝ) - ((L0889Lo i).toQ : ℝ) ≤ ((L0889Wq i).toQ : ℝ) := by
  intro i
  have h : (L0889Cq i).toQ - (L0889Lo i).toQ ≤ (L0889Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0889Hwhi : ∀ i, ((L0889Hi i).toQ : ℝ) - ((L0889Cq i).toQ : ℝ) ≤ ((L0889Wq i).toQ : ℝ) := by
  intro i
  have h : (L0889Hi i).toQ - (L0889Cq i).toQ ≤ (L0889Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0889Ctx : NLCtx L0889Cert :=
  mkCtx L0889Cert L0889Hlo L0889Hhi L0889Hwlo L0889Hwhi

/-- **The packed terminal accepts `L0889`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0889Term : pCheckTerm L0889W L0889Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0889TermPos : ∀ x ∈ L0889Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0889Ctx) L0889W_le L0889W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0889Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0889Shape pshapes_len)
    L0889Shape hpos hfoldPS L0889Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0889Bank {x : Fin 6 → ℝ} (hx : x ∈ L0889Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0889TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0890 -/

def L0890Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0890Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0890Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0890Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0890Cert : NLICert6 := mkRad2Cert L0890Lo L0890Hi L0890Cq L0890Wq

def L0890W : Fin 6 → PInt := rad2W L0890Cert

theorem L0890W_le : ∀ i, (L0890Cert.wq i).toQ ≤ (L0890W i).toQ := rad2W_le _

theorem L0890W_nonneg : ∀ i, 0 ≤ (L0890Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0890Wq i).toQ := by fin_cases i <;> norm_num [L0890Wq, QR.toQ]
  exact h

theorem L0890Shape : L0890Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0890Hlo : ∀ i, ((L0890Lo i).toQ : ℝ) ≤ ((L0890Cq i).toQ : ℝ) := by
  intro i
  have h : (L0890Lo i).toQ ≤ (L0890Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0890Hhi : ∀ i, ((L0890Cq i).toQ : ℝ) ≤ ((L0890Hi i).toQ : ℝ) := by
  intro i
  have h : (L0890Cq i).toQ ≤ (L0890Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0890Hwlo : ∀ i, ((L0890Cq i).toQ : ℝ) - ((L0890Lo i).toQ : ℝ) ≤ ((L0890Wq i).toQ : ℝ) := by
  intro i
  have h : (L0890Cq i).toQ - (L0890Lo i).toQ ≤ (L0890Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0890Hwhi : ∀ i, ((L0890Hi i).toQ : ℝ) - ((L0890Cq i).toQ : ℝ) ≤ ((L0890Wq i).toQ : ℝ) := by
  intro i
  have h : (L0890Hi i).toQ - (L0890Cq i).toQ ≤ (L0890Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0890Ctx : NLCtx L0890Cert :=
  mkCtx L0890Cert L0890Hlo L0890Hhi L0890Hwlo L0890Hwhi

/-- **The packed terminal accepts `L0890`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0890Term : pCheckTerm L0890W L0890Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0890TermPos : ∀ x ∈ L0890Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0890Ctx) L0890W_le L0890W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0890Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0890Shape pshapes_len)
    L0890Shape hpos hfoldPS L0890Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0890Bank {x : Fin 6 → ℝ} (hx : x ∈ L0890Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0890TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0891 -/

def L0891Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0891Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0891Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0891Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0891Cert : NLICert6 := mkRad2Cert L0891Lo L0891Hi L0891Cq L0891Wq

def L0891W : Fin 6 → PInt := rad2W L0891Cert

theorem L0891W_le : ∀ i, (L0891Cert.wq i).toQ ≤ (L0891W i).toQ := rad2W_le _

theorem L0891W_nonneg : ∀ i, 0 ≤ (L0891Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0891Wq i).toQ := by fin_cases i <;> norm_num [L0891Wq, QR.toQ]
  exact h

theorem L0891Shape : L0891Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0891Hlo : ∀ i, ((L0891Lo i).toQ : ℝ) ≤ ((L0891Cq i).toQ : ℝ) := by
  intro i
  have h : (L0891Lo i).toQ ≤ (L0891Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0891Hhi : ∀ i, ((L0891Cq i).toQ : ℝ) ≤ ((L0891Hi i).toQ : ℝ) := by
  intro i
  have h : (L0891Cq i).toQ ≤ (L0891Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0891Hwlo : ∀ i, ((L0891Cq i).toQ : ℝ) - ((L0891Lo i).toQ : ℝ) ≤ ((L0891Wq i).toQ : ℝ) := by
  intro i
  have h : (L0891Cq i).toQ - (L0891Lo i).toQ ≤ (L0891Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0891Hwhi : ∀ i, ((L0891Hi i).toQ : ℝ) - ((L0891Cq i).toQ : ℝ) ≤ ((L0891Wq i).toQ : ℝ) := by
  intro i
  have h : (L0891Hi i).toQ - (L0891Cq i).toQ ≤ (L0891Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0891Ctx : NLCtx L0891Cert :=
  mkCtx L0891Cert L0891Hlo L0891Hhi L0891Hwlo L0891Hwhi

/-- **The packed terminal accepts `L0891`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0891Term : pCheckTerm L0891W L0891Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0891TermPos : ∀ x ∈ L0891Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0891Ctx) L0891W_le L0891W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0891Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0891Shape pshapes_len)
    L0891Shape hpos hfoldPS L0891Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0891Bank {x : Fin 6 → ℝ} (hx : x ∈ L0891Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0891TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0892 -/

def L0892Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0892Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0892Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0892Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0892Cert : NLICert6 := mkRad2Cert L0892Lo L0892Hi L0892Cq L0892Wq

def L0892W : Fin 6 → PInt := rad2W L0892Cert

theorem L0892W_le : ∀ i, (L0892Cert.wq i).toQ ≤ (L0892W i).toQ := rad2W_le _

theorem L0892W_nonneg : ∀ i, 0 ≤ (L0892Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0892Wq i).toQ := by fin_cases i <;> norm_num [L0892Wq, QR.toQ]
  exact h

theorem L0892Shape : L0892Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0892Hlo : ∀ i, ((L0892Lo i).toQ : ℝ) ≤ ((L0892Cq i).toQ : ℝ) := by
  intro i
  have h : (L0892Lo i).toQ ≤ (L0892Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0892Hhi : ∀ i, ((L0892Cq i).toQ : ℝ) ≤ ((L0892Hi i).toQ : ℝ) := by
  intro i
  have h : (L0892Cq i).toQ ≤ (L0892Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0892Hwlo : ∀ i, ((L0892Cq i).toQ : ℝ) - ((L0892Lo i).toQ : ℝ) ≤ ((L0892Wq i).toQ : ℝ) := by
  intro i
  have h : (L0892Cq i).toQ - (L0892Lo i).toQ ≤ (L0892Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0892Hwhi : ∀ i, ((L0892Hi i).toQ : ℝ) - ((L0892Cq i).toQ : ℝ) ≤ ((L0892Wq i).toQ : ℝ) := by
  intro i
  have h : (L0892Hi i).toQ - (L0892Cq i).toQ ≤ (L0892Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0892Ctx : NLCtx L0892Cert :=
  mkCtx L0892Cert L0892Hlo L0892Hhi L0892Hwlo L0892Hwhi

/-- **The packed terminal accepts `L0892`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0892Term : pCheckTerm L0892W L0892Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0892TermPos : ∀ x ∈ L0892Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0892Ctx) L0892W_le L0892W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0892Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0892Shape pshapes_len)
    L0892Shape hpos hfoldPS L0892Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0892Bank {x : Fin 6 → ℝ} (hx : x ∈ L0892Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0892TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0893 -/

def L0893Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0893Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0893Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0893Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0893Cert : NLICert6 := mkRad2Cert L0893Lo L0893Hi L0893Cq L0893Wq

def L0893W : Fin 6 → PInt := rad2W L0893Cert

theorem L0893W_le : ∀ i, (L0893Cert.wq i).toQ ≤ (L0893W i).toQ := rad2W_le _

theorem L0893W_nonneg : ∀ i, 0 ≤ (L0893Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0893Wq i).toQ := by fin_cases i <;> norm_num [L0893Wq, QR.toQ]
  exact h

theorem L0893Shape : L0893Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0893Hlo : ∀ i, ((L0893Lo i).toQ : ℝ) ≤ ((L0893Cq i).toQ : ℝ) := by
  intro i
  have h : (L0893Lo i).toQ ≤ (L0893Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0893Hhi : ∀ i, ((L0893Cq i).toQ : ℝ) ≤ ((L0893Hi i).toQ : ℝ) := by
  intro i
  have h : (L0893Cq i).toQ ≤ (L0893Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0893Hwlo : ∀ i, ((L0893Cq i).toQ : ℝ) - ((L0893Lo i).toQ : ℝ) ≤ ((L0893Wq i).toQ : ℝ) := by
  intro i
  have h : (L0893Cq i).toQ - (L0893Lo i).toQ ≤ (L0893Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0893Hwhi : ∀ i, ((L0893Hi i).toQ : ℝ) - ((L0893Cq i).toQ : ℝ) ≤ ((L0893Wq i).toQ : ℝ) := by
  intro i
  have h : (L0893Hi i).toQ - (L0893Cq i).toQ ≤ (L0893Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0893Ctx : NLCtx L0893Cert :=
  mkCtx L0893Cert L0893Hlo L0893Hhi L0893Hwlo L0893Hwhi

/-- **The packed terminal accepts `L0893`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0893Term : pCheckTerm L0893W L0893Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0893TermPos : ∀ x ∈ L0893Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0893Ctx) L0893W_le L0893W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0893Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0893Shape pshapes_len)
    L0893Shape hpos hfoldPS L0893Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0893Bank {x : Fin 6 → ℝ} (hx : x ∈ L0893Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0893TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0894 -/

def L0894Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0894Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0894Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0894Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0894Cert : NLICert6 := mkRad2Cert L0894Lo L0894Hi L0894Cq L0894Wq

def L0894W : Fin 6 → PInt := rad2W L0894Cert

theorem L0894W_le : ∀ i, (L0894Cert.wq i).toQ ≤ (L0894W i).toQ := rad2W_le _

theorem L0894W_nonneg : ∀ i, 0 ≤ (L0894Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0894Wq i).toQ := by fin_cases i <;> norm_num [L0894Wq, QR.toQ]
  exact h

theorem L0894Shape : L0894Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0894Hlo : ∀ i, ((L0894Lo i).toQ : ℝ) ≤ ((L0894Cq i).toQ : ℝ) := by
  intro i
  have h : (L0894Lo i).toQ ≤ (L0894Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0894Hhi : ∀ i, ((L0894Cq i).toQ : ℝ) ≤ ((L0894Hi i).toQ : ℝ) := by
  intro i
  have h : (L0894Cq i).toQ ≤ (L0894Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0894Hwlo : ∀ i, ((L0894Cq i).toQ : ℝ) - ((L0894Lo i).toQ : ℝ) ≤ ((L0894Wq i).toQ : ℝ) := by
  intro i
  have h : (L0894Cq i).toQ - (L0894Lo i).toQ ≤ (L0894Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0894Hwhi : ∀ i, ((L0894Hi i).toQ : ℝ) - ((L0894Cq i).toQ : ℝ) ≤ ((L0894Wq i).toQ : ℝ) := by
  intro i
  have h : (L0894Hi i).toQ - (L0894Cq i).toQ ≤ (L0894Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0894Ctx : NLCtx L0894Cert :=
  mkCtx L0894Cert L0894Hlo L0894Hhi L0894Hwlo L0894Hwhi

/-- **The packed terminal accepts `L0894`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0894Term : pCheckTerm L0894W L0894Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0894TermPos : ∀ x ∈ L0894Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0894Ctx) L0894W_le L0894W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0894Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0894Shape pshapes_len)
    L0894Shape hpos hfoldPS L0894Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0894Bank {x : Fin 6 → ℝ} (hx : x ∈ L0894Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0894TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0895 -/

def L0895Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0895Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0895Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0895Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0895Cert : NLICert6 := mkRad2Cert L0895Lo L0895Hi L0895Cq L0895Wq

def L0895W : Fin 6 → PInt := rad2W L0895Cert

theorem L0895W_le : ∀ i, (L0895Cert.wq i).toQ ≤ (L0895W i).toQ := rad2W_le _

theorem L0895W_nonneg : ∀ i, 0 ≤ (L0895Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0895Wq i).toQ := by fin_cases i <;> norm_num [L0895Wq, QR.toQ]
  exact h

theorem L0895Shape : L0895Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0895Hlo : ∀ i, ((L0895Lo i).toQ : ℝ) ≤ ((L0895Cq i).toQ : ℝ) := by
  intro i
  have h : (L0895Lo i).toQ ≤ (L0895Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0895Hhi : ∀ i, ((L0895Cq i).toQ : ℝ) ≤ ((L0895Hi i).toQ : ℝ) := by
  intro i
  have h : (L0895Cq i).toQ ≤ (L0895Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0895Hwlo : ∀ i, ((L0895Cq i).toQ : ℝ) - ((L0895Lo i).toQ : ℝ) ≤ ((L0895Wq i).toQ : ℝ) := by
  intro i
  have h : (L0895Cq i).toQ - (L0895Lo i).toQ ≤ (L0895Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0895Hwhi : ∀ i, ((L0895Hi i).toQ : ℝ) - ((L0895Cq i).toQ : ℝ) ≤ ((L0895Wq i).toQ : ℝ) := by
  intro i
  have h : (L0895Hi i).toQ - (L0895Cq i).toQ ≤ (L0895Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0895Ctx : NLCtx L0895Cert :=
  mkCtx L0895Cert L0895Hlo L0895Hhi L0895Hwlo L0895Hwhi

/-- **The packed terminal accepts `L0895`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0895Term : pCheckTerm L0895W L0895Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0895TermPos : ∀ x ∈ L0895Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0895Ctx) L0895W_le L0895W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0895Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0895Shape pshapes_len)
    L0895Shape hpos hfoldPS L0895Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0895Bank {x : Fin 6 → ℝ} (hx : x ∈ L0895Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0895TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
