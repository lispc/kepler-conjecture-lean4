/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_049 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0784 -/

def L0784Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0784Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0784Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0784Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0784Cert : NLICert6 := mkRad2Cert L0784Lo L0784Hi L0784Cq L0784Wq

def L0784W : Fin 6 → PInt := rad2W L0784Cert

theorem L0784W_le : ∀ i, (L0784Cert.wq i).toQ ≤ (L0784W i).toQ := rad2W_le _

theorem L0784W_nonneg : ∀ i, 0 ≤ (L0784Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0784Wq i).toQ := by fin_cases i <;> norm_num [L0784Wq, QR.toQ]
  exact h

theorem L0784Shape : L0784Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0784Hlo : ∀ i, ((L0784Lo i).toQ : ℝ) ≤ ((L0784Cq i).toQ : ℝ) := by
  intro i
  have h : (L0784Lo i).toQ ≤ (L0784Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0784Hhi : ∀ i, ((L0784Cq i).toQ : ℝ) ≤ ((L0784Hi i).toQ : ℝ) := by
  intro i
  have h : (L0784Cq i).toQ ≤ (L0784Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0784Hwlo : ∀ i, ((L0784Cq i).toQ : ℝ) - ((L0784Lo i).toQ : ℝ) ≤ ((L0784Wq i).toQ : ℝ) := by
  intro i
  have h : (L0784Cq i).toQ - (L0784Lo i).toQ ≤ (L0784Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0784Hwhi : ∀ i, ((L0784Hi i).toQ : ℝ) - ((L0784Cq i).toQ : ℝ) ≤ ((L0784Wq i).toQ : ℝ) := by
  intro i
  have h : (L0784Hi i).toQ - (L0784Cq i).toQ ≤ (L0784Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0784Ctx : NLCtx L0784Cert :=
  mkCtx L0784Cert L0784Hlo L0784Hhi L0784Hwlo L0784Hwhi

/-- **The packed terminal accepts `L0784`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0784Term : pCheckTerm L0784W L0784Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0784TermPos : ∀ x ∈ L0784Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0784Ctx) L0784W_le L0784W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0784Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0784Shape pshapes_len)
    L0784Shape hpos hfoldPS L0784Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0784Bank {x : Fin 6 → ℝ} (hx : x ∈ L0784Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0784TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0785 -/

def L0785Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0785Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0785Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0785Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0785Cert : NLICert6 := mkRad2Cert L0785Lo L0785Hi L0785Cq L0785Wq

def L0785W : Fin 6 → PInt := rad2W L0785Cert

theorem L0785W_le : ∀ i, (L0785Cert.wq i).toQ ≤ (L0785W i).toQ := rad2W_le _

theorem L0785W_nonneg : ∀ i, 0 ≤ (L0785Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0785Wq i).toQ := by fin_cases i <;> norm_num [L0785Wq, QR.toQ]
  exact h

theorem L0785Shape : L0785Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0785Hlo : ∀ i, ((L0785Lo i).toQ : ℝ) ≤ ((L0785Cq i).toQ : ℝ) := by
  intro i
  have h : (L0785Lo i).toQ ≤ (L0785Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0785Hhi : ∀ i, ((L0785Cq i).toQ : ℝ) ≤ ((L0785Hi i).toQ : ℝ) := by
  intro i
  have h : (L0785Cq i).toQ ≤ (L0785Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0785Hwlo : ∀ i, ((L0785Cq i).toQ : ℝ) - ((L0785Lo i).toQ : ℝ) ≤ ((L0785Wq i).toQ : ℝ) := by
  intro i
  have h : (L0785Cq i).toQ - (L0785Lo i).toQ ≤ (L0785Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0785Hwhi : ∀ i, ((L0785Hi i).toQ : ℝ) - ((L0785Cq i).toQ : ℝ) ≤ ((L0785Wq i).toQ : ℝ) := by
  intro i
  have h : (L0785Hi i).toQ - (L0785Cq i).toQ ≤ (L0785Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0785Ctx : NLCtx L0785Cert :=
  mkCtx L0785Cert L0785Hlo L0785Hhi L0785Hwlo L0785Hwhi

/-- **The packed terminal accepts `L0785`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0785Term : pCheckTerm L0785W L0785Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0785TermPos : ∀ x ∈ L0785Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0785Ctx) L0785W_le L0785W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0785Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0785Shape pshapes_len)
    L0785Shape hpos hfoldPS L0785Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0785Bank {x : Fin 6 → ℝ} (hx : x ∈ L0785Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0785TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0786 -/

def L0786Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0786Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0786Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0786Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0786Cert : NLICert6 := mkRad2Cert L0786Lo L0786Hi L0786Cq L0786Wq

def L0786W : Fin 6 → PInt := rad2W L0786Cert

theorem L0786W_le : ∀ i, (L0786Cert.wq i).toQ ≤ (L0786W i).toQ := rad2W_le _

theorem L0786W_nonneg : ∀ i, 0 ≤ (L0786Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0786Wq i).toQ := by fin_cases i <;> norm_num [L0786Wq, QR.toQ]
  exact h

theorem L0786Shape : L0786Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0786Hlo : ∀ i, ((L0786Lo i).toQ : ℝ) ≤ ((L0786Cq i).toQ : ℝ) := by
  intro i
  have h : (L0786Lo i).toQ ≤ (L0786Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0786Hhi : ∀ i, ((L0786Cq i).toQ : ℝ) ≤ ((L0786Hi i).toQ : ℝ) := by
  intro i
  have h : (L0786Cq i).toQ ≤ (L0786Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0786Hwlo : ∀ i, ((L0786Cq i).toQ : ℝ) - ((L0786Lo i).toQ : ℝ) ≤ ((L0786Wq i).toQ : ℝ) := by
  intro i
  have h : (L0786Cq i).toQ - (L0786Lo i).toQ ≤ (L0786Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0786Hwhi : ∀ i, ((L0786Hi i).toQ : ℝ) - ((L0786Cq i).toQ : ℝ) ≤ ((L0786Wq i).toQ : ℝ) := by
  intro i
  have h : (L0786Hi i).toQ - (L0786Cq i).toQ ≤ (L0786Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0786Ctx : NLCtx L0786Cert :=
  mkCtx L0786Cert L0786Hlo L0786Hhi L0786Hwlo L0786Hwhi

/-- **The packed terminal accepts `L0786`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0786Term : pCheckTerm L0786W L0786Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0786TermPos : ∀ x ∈ L0786Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0786Ctx) L0786W_le L0786W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0786Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0786Shape pshapes_len)
    L0786Shape hpos hfoldPS L0786Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0786Bank {x : Fin 6 → ℝ} (hx : x ∈ L0786Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0786TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0787 -/

def L0787Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0787Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0787Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0787Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0787Cert : NLICert6 := mkRad2Cert L0787Lo L0787Hi L0787Cq L0787Wq

def L0787W : Fin 6 → PInt := rad2W L0787Cert

theorem L0787W_le : ∀ i, (L0787Cert.wq i).toQ ≤ (L0787W i).toQ := rad2W_le _

theorem L0787W_nonneg : ∀ i, 0 ≤ (L0787Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0787Wq i).toQ := by fin_cases i <;> norm_num [L0787Wq, QR.toQ]
  exact h

theorem L0787Shape : L0787Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0787Hlo : ∀ i, ((L0787Lo i).toQ : ℝ) ≤ ((L0787Cq i).toQ : ℝ) := by
  intro i
  have h : (L0787Lo i).toQ ≤ (L0787Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0787Hhi : ∀ i, ((L0787Cq i).toQ : ℝ) ≤ ((L0787Hi i).toQ : ℝ) := by
  intro i
  have h : (L0787Cq i).toQ ≤ (L0787Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0787Hwlo : ∀ i, ((L0787Cq i).toQ : ℝ) - ((L0787Lo i).toQ : ℝ) ≤ ((L0787Wq i).toQ : ℝ) := by
  intro i
  have h : (L0787Cq i).toQ - (L0787Lo i).toQ ≤ (L0787Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0787Hwhi : ∀ i, ((L0787Hi i).toQ : ℝ) - ((L0787Cq i).toQ : ℝ) ≤ ((L0787Wq i).toQ : ℝ) := by
  intro i
  have h : (L0787Hi i).toQ - (L0787Cq i).toQ ≤ (L0787Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0787Ctx : NLCtx L0787Cert :=
  mkCtx L0787Cert L0787Hlo L0787Hhi L0787Hwlo L0787Hwhi

/-- **The packed terminal accepts `L0787`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0787Term : pCheckTerm L0787W L0787Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0787TermPos : ∀ x ∈ L0787Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0787Ctx) L0787W_le L0787W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0787Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0787Shape pshapes_len)
    L0787Shape hpos hfoldPS L0787Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0787Bank {x : Fin 6 → ℝ} (hx : x ∈ L0787Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0787TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0788 -/

def L0788Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0788Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0788Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0788Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0788Cert : NLICert6 := mkRad2Cert L0788Lo L0788Hi L0788Cq L0788Wq

def L0788W : Fin 6 → PInt := rad2W L0788Cert

theorem L0788W_le : ∀ i, (L0788Cert.wq i).toQ ≤ (L0788W i).toQ := rad2W_le _

theorem L0788W_nonneg : ∀ i, 0 ≤ (L0788Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0788Wq i).toQ := by fin_cases i <;> norm_num [L0788Wq, QR.toQ]
  exact h

theorem L0788Shape : L0788Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0788Hlo : ∀ i, ((L0788Lo i).toQ : ℝ) ≤ ((L0788Cq i).toQ : ℝ) := by
  intro i
  have h : (L0788Lo i).toQ ≤ (L0788Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0788Hhi : ∀ i, ((L0788Cq i).toQ : ℝ) ≤ ((L0788Hi i).toQ : ℝ) := by
  intro i
  have h : (L0788Cq i).toQ ≤ (L0788Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0788Hwlo : ∀ i, ((L0788Cq i).toQ : ℝ) - ((L0788Lo i).toQ : ℝ) ≤ ((L0788Wq i).toQ : ℝ) := by
  intro i
  have h : (L0788Cq i).toQ - (L0788Lo i).toQ ≤ (L0788Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0788Hwhi : ∀ i, ((L0788Hi i).toQ : ℝ) - ((L0788Cq i).toQ : ℝ) ≤ ((L0788Wq i).toQ : ℝ) := by
  intro i
  have h : (L0788Hi i).toQ - (L0788Cq i).toQ ≤ (L0788Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0788Ctx : NLCtx L0788Cert :=
  mkCtx L0788Cert L0788Hlo L0788Hhi L0788Hwlo L0788Hwhi

/-- **The packed terminal accepts `L0788`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0788Term : pCheckTerm L0788W L0788Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0788TermPos : ∀ x ∈ L0788Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0788Ctx) L0788W_le L0788W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0788Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0788Shape pshapes_len)
    L0788Shape hpos hfoldPS L0788Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0788Bank {x : Fin 6 → ℝ} (hx : x ∈ L0788Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0788TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0789 -/

def L0789Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0789Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0789Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0789Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0789Cert : NLICert6 := mkRad2Cert L0789Lo L0789Hi L0789Cq L0789Wq

def L0789W : Fin 6 → PInt := rad2W L0789Cert

theorem L0789W_le : ∀ i, (L0789Cert.wq i).toQ ≤ (L0789W i).toQ := rad2W_le _

theorem L0789W_nonneg : ∀ i, 0 ≤ (L0789Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0789Wq i).toQ := by fin_cases i <;> norm_num [L0789Wq, QR.toQ]
  exact h

theorem L0789Shape : L0789Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0789Hlo : ∀ i, ((L0789Lo i).toQ : ℝ) ≤ ((L0789Cq i).toQ : ℝ) := by
  intro i
  have h : (L0789Lo i).toQ ≤ (L0789Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0789Hhi : ∀ i, ((L0789Cq i).toQ : ℝ) ≤ ((L0789Hi i).toQ : ℝ) := by
  intro i
  have h : (L0789Cq i).toQ ≤ (L0789Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0789Hwlo : ∀ i, ((L0789Cq i).toQ : ℝ) - ((L0789Lo i).toQ : ℝ) ≤ ((L0789Wq i).toQ : ℝ) := by
  intro i
  have h : (L0789Cq i).toQ - (L0789Lo i).toQ ≤ (L0789Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0789Hwhi : ∀ i, ((L0789Hi i).toQ : ℝ) - ((L0789Cq i).toQ : ℝ) ≤ ((L0789Wq i).toQ : ℝ) := by
  intro i
  have h : (L0789Hi i).toQ - (L0789Cq i).toQ ≤ (L0789Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0789Ctx : NLCtx L0789Cert :=
  mkCtx L0789Cert L0789Hlo L0789Hhi L0789Hwlo L0789Hwhi

/-- **The packed terminal accepts `L0789`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0789Term : pCheckTerm L0789W L0789Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0789TermPos : ∀ x ∈ L0789Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0789Ctx) L0789W_le L0789W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0789Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0789Shape pshapes_len)
    L0789Shape hpos hfoldPS L0789Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0789Bank {x : Fin 6 → ℝ} (hx : x ∈ L0789Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0789TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0790 -/

def L0790Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0790Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0790Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0790Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0790Cert : NLICert6 := mkRad2Cert L0790Lo L0790Hi L0790Cq L0790Wq

def L0790W : Fin 6 → PInt := rad2W L0790Cert

theorem L0790W_le : ∀ i, (L0790Cert.wq i).toQ ≤ (L0790W i).toQ := rad2W_le _

theorem L0790W_nonneg : ∀ i, 0 ≤ (L0790Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0790Wq i).toQ := by fin_cases i <;> norm_num [L0790Wq, QR.toQ]
  exact h

theorem L0790Shape : L0790Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0790Hlo : ∀ i, ((L0790Lo i).toQ : ℝ) ≤ ((L0790Cq i).toQ : ℝ) := by
  intro i
  have h : (L0790Lo i).toQ ≤ (L0790Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0790Hhi : ∀ i, ((L0790Cq i).toQ : ℝ) ≤ ((L0790Hi i).toQ : ℝ) := by
  intro i
  have h : (L0790Cq i).toQ ≤ (L0790Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0790Hwlo : ∀ i, ((L0790Cq i).toQ : ℝ) - ((L0790Lo i).toQ : ℝ) ≤ ((L0790Wq i).toQ : ℝ) := by
  intro i
  have h : (L0790Cq i).toQ - (L0790Lo i).toQ ≤ (L0790Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0790Hwhi : ∀ i, ((L0790Hi i).toQ : ℝ) - ((L0790Cq i).toQ : ℝ) ≤ ((L0790Wq i).toQ : ℝ) := by
  intro i
  have h : (L0790Hi i).toQ - (L0790Cq i).toQ ≤ (L0790Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0790Ctx : NLCtx L0790Cert :=
  mkCtx L0790Cert L0790Hlo L0790Hhi L0790Hwlo L0790Hwhi

/-- **The packed terminal accepts `L0790`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0790Term : pCheckTerm L0790W L0790Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0790TermPos : ∀ x ∈ L0790Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0790Ctx) L0790W_le L0790W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0790Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0790Shape pshapes_len)
    L0790Shape hpos hfoldPS L0790Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0790Bank {x : Fin 6 → ℝ} (hx : x ∈ L0790Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0790TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0791 -/

def L0791Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0791Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0791Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0791Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0791Cert : NLICert6 := mkRad2Cert L0791Lo L0791Hi L0791Cq L0791Wq

def L0791W : Fin 6 → PInt := rad2W L0791Cert

theorem L0791W_le : ∀ i, (L0791Cert.wq i).toQ ≤ (L0791W i).toQ := rad2W_le _

theorem L0791W_nonneg : ∀ i, 0 ≤ (L0791Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0791Wq i).toQ := by fin_cases i <;> norm_num [L0791Wq, QR.toQ]
  exact h

theorem L0791Shape : L0791Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0791Hlo : ∀ i, ((L0791Lo i).toQ : ℝ) ≤ ((L0791Cq i).toQ : ℝ) := by
  intro i
  have h : (L0791Lo i).toQ ≤ (L0791Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0791Hhi : ∀ i, ((L0791Cq i).toQ : ℝ) ≤ ((L0791Hi i).toQ : ℝ) := by
  intro i
  have h : (L0791Cq i).toQ ≤ (L0791Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0791Hwlo : ∀ i, ((L0791Cq i).toQ : ℝ) - ((L0791Lo i).toQ : ℝ) ≤ ((L0791Wq i).toQ : ℝ) := by
  intro i
  have h : (L0791Cq i).toQ - (L0791Lo i).toQ ≤ (L0791Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0791Hwhi : ∀ i, ((L0791Hi i).toQ : ℝ) - ((L0791Cq i).toQ : ℝ) ≤ ((L0791Wq i).toQ : ℝ) := by
  intro i
  have h : (L0791Hi i).toQ - (L0791Cq i).toQ ≤ (L0791Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0791Ctx : NLCtx L0791Cert :=
  mkCtx L0791Cert L0791Hlo L0791Hhi L0791Hwlo L0791Hwhi

/-- **The packed terminal accepts `L0791`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0791Term : pCheckTerm L0791W L0791Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0791TermPos : ∀ x ∈ L0791Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0791Ctx) L0791W_le L0791W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0791Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0791Shape pshapes_len)
    L0791Shape hpos hfoldPS L0791Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0791Bank {x : Fin 6 → ℝ} (hx : x ∈ L0791Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0791TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0792 -/

def L0792Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0792Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0792Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0792Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0792Cert : NLICert6 := mkRad2Cert L0792Lo L0792Hi L0792Cq L0792Wq

def L0792W : Fin 6 → PInt := rad2W L0792Cert

theorem L0792W_le : ∀ i, (L0792Cert.wq i).toQ ≤ (L0792W i).toQ := rad2W_le _

theorem L0792W_nonneg : ∀ i, 0 ≤ (L0792Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0792Wq i).toQ := by fin_cases i <;> norm_num [L0792Wq, QR.toQ]
  exact h

theorem L0792Shape : L0792Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0792Hlo : ∀ i, ((L0792Lo i).toQ : ℝ) ≤ ((L0792Cq i).toQ : ℝ) := by
  intro i
  have h : (L0792Lo i).toQ ≤ (L0792Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0792Hhi : ∀ i, ((L0792Cq i).toQ : ℝ) ≤ ((L0792Hi i).toQ : ℝ) := by
  intro i
  have h : (L0792Cq i).toQ ≤ (L0792Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0792Hwlo : ∀ i, ((L0792Cq i).toQ : ℝ) - ((L0792Lo i).toQ : ℝ) ≤ ((L0792Wq i).toQ : ℝ) := by
  intro i
  have h : (L0792Cq i).toQ - (L0792Lo i).toQ ≤ (L0792Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0792Hwhi : ∀ i, ((L0792Hi i).toQ : ℝ) - ((L0792Cq i).toQ : ℝ) ≤ ((L0792Wq i).toQ : ℝ) := by
  intro i
  have h : (L0792Hi i).toQ - (L0792Cq i).toQ ≤ (L0792Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0792Ctx : NLCtx L0792Cert :=
  mkCtx L0792Cert L0792Hlo L0792Hhi L0792Hwlo L0792Hwhi

/-- **The packed terminal accepts `L0792`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0792Term : pCheckTerm L0792W L0792Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0792TermPos : ∀ x ∈ L0792Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0792Ctx) L0792W_le L0792W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0792Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0792Shape pshapes_len)
    L0792Shape hpos hfoldPS L0792Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0792Bank {x : Fin 6 → ℝ} (hx : x ∈ L0792Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0792TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0793 -/

def L0793Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0793Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0793Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0793Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0793Cert : NLICert6 := mkRad2Cert L0793Lo L0793Hi L0793Cq L0793Wq

def L0793W : Fin 6 → PInt := rad2W L0793Cert

theorem L0793W_le : ∀ i, (L0793Cert.wq i).toQ ≤ (L0793W i).toQ := rad2W_le _

theorem L0793W_nonneg : ∀ i, 0 ≤ (L0793Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0793Wq i).toQ := by fin_cases i <;> norm_num [L0793Wq, QR.toQ]
  exact h

theorem L0793Shape : L0793Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0793Hlo : ∀ i, ((L0793Lo i).toQ : ℝ) ≤ ((L0793Cq i).toQ : ℝ) := by
  intro i
  have h : (L0793Lo i).toQ ≤ (L0793Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0793Hhi : ∀ i, ((L0793Cq i).toQ : ℝ) ≤ ((L0793Hi i).toQ : ℝ) := by
  intro i
  have h : (L0793Cq i).toQ ≤ (L0793Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0793Hwlo : ∀ i, ((L0793Cq i).toQ : ℝ) - ((L0793Lo i).toQ : ℝ) ≤ ((L0793Wq i).toQ : ℝ) := by
  intro i
  have h : (L0793Cq i).toQ - (L0793Lo i).toQ ≤ (L0793Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0793Hwhi : ∀ i, ((L0793Hi i).toQ : ℝ) - ((L0793Cq i).toQ : ℝ) ≤ ((L0793Wq i).toQ : ℝ) := by
  intro i
  have h : (L0793Hi i).toQ - (L0793Cq i).toQ ≤ (L0793Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0793Ctx : NLCtx L0793Cert :=
  mkCtx L0793Cert L0793Hlo L0793Hhi L0793Hwlo L0793Hwhi

/-- **The packed terminal accepts `L0793`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0793Term : pCheckTerm L0793W L0793Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0793TermPos : ∀ x ∈ L0793Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0793Ctx) L0793W_le L0793W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0793Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0793Shape pshapes_len)
    L0793Shape hpos hfoldPS L0793Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0793Bank {x : Fin 6 → ℝ} (hx : x ∈ L0793Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0793TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0794 -/

def L0794Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0794Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0794Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0794Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0794Cert : NLICert6 := mkRad2Cert L0794Lo L0794Hi L0794Cq L0794Wq

def L0794W : Fin 6 → PInt := rad2W L0794Cert

theorem L0794W_le : ∀ i, (L0794Cert.wq i).toQ ≤ (L0794W i).toQ := rad2W_le _

theorem L0794W_nonneg : ∀ i, 0 ≤ (L0794Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0794Wq i).toQ := by fin_cases i <;> norm_num [L0794Wq, QR.toQ]
  exact h

theorem L0794Shape : L0794Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0794Hlo : ∀ i, ((L0794Lo i).toQ : ℝ) ≤ ((L0794Cq i).toQ : ℝ) := by
  intro i
  have h : (L0794Lo i).toQ ≤ (L0794Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0794Hhi : ∀ i, ((L0794Cq i).toQ : ℝ) ≤ ((L0794Hi i).toQ : ℝ) := by
  intro i
  have h : (L0794Cq i).toQ ≤ (L0794Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0794Hwlo : ∀ i, ((L0794Cq i).toQ : ℝ) - ((L0794Lo i).toQ : ℝ) ≤ ((L0794Wq i).toQ : ℝ) := by
  intro i
  have h : (L0794Cq i).toQ - (L0794Lo i).toQ ≤ (L0794Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0794Hwhi : ∀ i, ((L0794Hi i).toQ : ℝ) - ((L0794Cq i).toQ : ℝ) ≤ ((L0794Wq i).toQ : ℝ) := by
  intro i
  have h : (L0794Hi i).toQ - (L0794Cq i).toQ ≤ (L0794Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0794Ctx : NLCtx L0794Cert :=
  mkCtx L0794Cert L0794Hlo L0794Hhi L0794Hwlo L0794Hwhi

/-- **The packed terminal accepts `L0794`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0794Term : pCheckTerm L0794W L0794Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0794TermPos : ∀ x ∈ L0794Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0794Ctx) L0794W_le L0794W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0794Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0794Shape pshapes_len)
    L0794Shape hpos hfoldPS L0794Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0794Bank {x : Fin 6 → ℝ} (hx : x ∈ L0794Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0794TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0795 -/

def L0795Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0795Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0795Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0795Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0795Cert : NLICert6 := mkRad2Cert L0795Lo L0795Hi L0795Cq L0795Wq

def L0795W : Fin 6 → PInt := rad2W L0795Cert

theorem L0795W_le : ∀ i, (L0795Cert.wq i).toQ ≤ (L0795W i).toQ := rad2W_le _

theorem L0795W_nonneg : ∀ i, 0 ≤ (L0795Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0795Wq i).toQ := by fin_cases i <;> norm_num [L0795Wq, QR.toQ]
  exact h

theorem L0795Shape : L0795Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0795Hlo : ∀ i, ((L0795Lo i).toQ : ℝ) ≤ ((L0795Cq i).toQ : ℝ) := by
  intro i
  have h : (L0795Lo i).toQ ≤ (L0795Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0795Hhi : ∀ i, ((L0795Cq i).toQ : ℝ) ≤ ((L0795Hi i).toQ : ℝ) := by
  intro i
  have h : (L0795Cq i).toQ ≤ (L0795Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0795Hwlo : ∀ i, ((L0795Cq i).toQ : ℝ) - ((L0795Lo i).toQ : ℝ) ≤ ((L0795Wq i).toQ : ℝ) := by
  intro i
  have h : (L0795Cq i).toQ - (L0795Lo i).toQ ≤ (L0795Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0795Hwhi : ∀ i, ((L0795Hi i).toQ : ℝ) - ((L0795Cq i).toQ : ℝ) ≤ ((L0795Wq i).toQ : ℝ) := by
  intro i
  have h : (L0795Hi i).toQ - (L0795Cq i).toQ ≤ (L0795Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0795Ctx : NLCtx L0795Cert :=
  mkCtx L0795Cert L0795Hlo L0795Hhi L0795Hwlo L0795Hwhi

/-- **The packed terminal accepts `L0795`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0795Term : pCheckTerm L0795W L0795Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0795TermPos : ∀ x ∈ L0795Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0795Ctx) L0795W_le L0795W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0795Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0795Shape pshapes_len)
    L0795Shape hpos hfoldPS L0795Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0795Bank {x : Fin 6 → ℝ} (hx : x ∈ L0795Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0795TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0796 -/

def L0796Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0796Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0796Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0796Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0796Cert : NLICert6 := mkRad2Cert L0796Lo L0796Hi L0796Cq L0796Wq

def L0796W : Fin 6 → PInt := rad2W L0796Cert

theorem L0796W_le : ∀ i, (L0796Cert.wq i).toQ ≤ (L0796W i).toQ := rad2W_le _

theorem L0796W_nonneg : ∀ i, 0 ≤ (L0796Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0796Wq i).toQ := by fin_cases i <;> norm_num [L0796Wq, QR.toQ]
  exact h

theorem L0796Shape : L0796Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0796Hlo : ∀ i, ((L0796Lo i).toQ : ℝ) ≤ ((L0796Cq i).toQ : ℝ) := by
  intro i
  have h : (L0796Lo i).toQ ≤ (L0796Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0796Hhi : ∀ i, ((L0796Cq i).toQ : ℝ) ≤ ((L0796Hi i).toQ : ℝ) := by
  intro i
  have h : (L0796Cq i).toQ ≤ (L0796Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0796Hwlo : ∀ i, ((L0796Cq i).toQ : ℝ) - ((L0796Lo i).toQ : ℝ) ≤ ((L0796Wq i).toQ : ℝ) := by
  intro i
  have h : (L0796Cq i).toQ - (L0796Lo i).toQ ≤ (L0796Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0796Hwhi : ∀ i, ((L0796Hi i).toQ : ℝ) - ((L0796Cq i).toQ : ℝ) ≤ ((L0796Wq i).toQ : ℝ) := by
  intro i
  have h : (L0796Hi i).toQ - (L0796Cq i).toQ ≤ (L0796Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0796Ctx : NLCtx L0796Cert :=
  mkCtx L0796Cert L0796Hlo L0796Hhi L0796Hwlo L0796Hwhi

/-- **The packed terminal accepts `L0796`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0796Term : pCheckTerm L0796W L0796Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0796TermPos : ∀ x ∈ L0796Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0796Ctx) L0796W_le L0796W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0796Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0796Shape pshapes_len)
    L0796Shape hpos hfoldPS L0796Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0796Bank {x : Fin 6 → ℝ} (hx : x ∈ L0796Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0796TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0797 -/

def L0797Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0797Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0797Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0797Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0797Cert : NLICert6 := mkRad2Cert L0797Lo L0797Hi L0797Cq L0797Wq

def L0797W : Fin 6 → PInt := rad2W L0797Cert

theorem L0797W_le : ∀ i, (L0797Cert.wq i).toQ ≤ (L0797W i).toQ := rad2W_le _

theorem L0797W_nonneg : ∀ i, 0 ≤ (L0797Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0797Wq i).toQ := by fin_cases i <;> norm_num [L0797Wq, QR.toQ]
  exact h

theorem L0797Shape : L0797Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0797Hlo : ∀ i, ((L0797Lo i).toQ : ℝ) ≤ ((L0797Cq i).toQ : ℝ) := by
  intro i
  have h : (L0797Lo i).toQ ≤ (L0797Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0797Hhi : ∀ i, ((L0797Cq i).toQ : ℝ) ≤ ((L0797Hi i).toQ : ℝ) := by
  intro i
  have h : (L0797Cq i).toQ ≤ (L0797Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0797Hwlo : ∀ i, ((L0797Cq i).toQ : ℝ) - ((L0797Lo i).toQ : ℝ) ≤ ((L0797Wq i).toQ : ℝ) := by
  intro i
  have h : (L0797Cq i).toQ - (L0797Lo i).toQ ≤ (L0797Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0797Hwhi : ∀ i, ((L0797Hi i).toQ : ℝ) - ((L0797Cq i).toQ : ℝ) ≤ ((L0797Wq i).toQ : ℝ) := by
  intro i
  have h : (L0797Hi i).toQ - (L0797Cq i).toQ ≤ (L0797Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0797Ctx : NLCtx L0797Cert :=
  mkCtx L0797Cert L0797Hlo L0797Hhi L0797Hwlo L0797Hwhi

/-- **The packed terminal accepts `L0797`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0797Term : pCheckTerm L0797W L0797Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0797TermPos : ∀ x ∈ L0797Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0797Ctx) L0797W_le L0797W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0797Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0797Shape pshapes_len)
    L0797Shape hpos hfoldPS L0797Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0797Bank {x : Fin 6 → ℝ} (hx : x ∈ L0797Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0797TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0798 -/

def L0798Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0798Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0798Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0798Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0798Cert : NLICert6 := mkRad2Cert L0798Lo L0798Hi L0798Cq L0798Wq

def L0798W : Fin 6 → PInt := rad2W L0798Cert

theorem L0798W_le : ∀ i, (L0798Cert.wq i).toQ ≤ (L0798W i).toQ := rad2W_le _

theorem L0798W_nonneg : ∀ i, 0 ≤ (L0798Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0798Wq i).toQ := by fin_cases i <;> norm_num [L0798Wq, QR.toQ]
  exact h

theorem L0798Shape : L0798Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0798Hlo : ∀ i, ((L0798Lo i).toQ : ℝ) ≤ ((L0798Cq i).toQ : ℝ) := by
  intro i
  have h : (L0798Lo i).toQ ≤ (L0798Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0798Hhi : ∀ i, ((L0798Cq i).toQ : ℝ) ≤ ((L0798Hi i).toQ : ℝ) := by
  intro i
  have h : (L0798Cq i).toQ ≤ (L0798Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0798Hwlo : ∀ i, ((L0798Cq i).toQ : ℝ) - ((L0798Lo i).toQ : ℝ) ≤ ((L0798Wq i).toQ : ℝ) := by
  intro i
  have h : (L0798Cq i).toQ - (L0798Lo i).toQ ≤ (L0798Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0798Hwhi : ∀ i, ((L0798Hi i).toQ : ℝ) - ((L0798Cq i).toQ : ℝ) ≤ ((L0798Wq i).toQ : ℝ) := by
  intro i
  have h : (L0798Hi i).toQ - (L0798Cq i).toQ ≤ (L0798Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0798Ctx : NLCtx L0798Cert :=
  mkCtx L0798Cert L0798Hlo L0798Hhi L0798Hwlo L0798Hwhi

/-- **The packed terminal accepts `L0798`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0798Term : pCheckTerm L0798W L0798Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0798TermPos : ∀ x ∈ L0798Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0798Ctx) L0798W_le L0798W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0798Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0798Shape pshapes_len)
    L0798Shape hpos hfoldPS L0798Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0798Bank {x : Fin 6 → ℝ} (hx : x ∈ L0798Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0798TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0799 -/

def L0799Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0799Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0799Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0799Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0799Cert : NLICert6 := mkRad2Cert L0799Lo L0799Hi L0799Cq L0799Wq

def L0799W : Fin 6 → PInt := rad2W L0799Cert

theorem L0799W_le : ∀ i, (L0799Cert.wq i).toQ ≤ (L0799W i).toQ := rad2W_le _

theorem L0799W_nonneg : ∀ i, 0 ≤ (L0799Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0799Wq i).toQ := by fin_cases i <;> norm_num [L0799Wq, QR.toQ]
  exact h

theorem L0799Shape : L0799Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0799Hlo : ∀ i, ((L0799Lo i).toQ : ℝ) ≤ ((L0799Cq i).toQ : ℝ) := by
  intro i
  have h : (L0799Lo i).toQ ≤ (L0799Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0799Hhi : ∀ i, ((L0799Cq i).toQ : ℝ) ≤ ((L0799Hi i).toQ : ℝ) := by
  intro i
  have h : (L0799Cq i).toQ ≤ (L0799Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0799Hwlo : ∀ i, ((L0799Cq i).toQ : ℝ) - ((L0799Lo i).toQ : ℝ) ≤ ((L0799Wq i).toQ : ℝ) := by
  intro i
  have h : (L0799Cq i).toQ - (L0799Lo i).toQ ≤ (L0799Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0799Hwhi : ∀ i, ((L0799Hi i).toQ : ℝ) - ((L0799Cq i).toQ : ℝ) ≤ ((L0799Wq i).toQ : ℝ) := by
  intro i
  have h : (L0799Hi i).toQ - (L0799Cq i).toQ ≤ (L0799Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0799Ctx : NLCtx L0799Cert :=
  mkCtx L0799Cert L0799Hlo L0799Hhi L0799Hwlo L0799Hwhi

/-- **The packed terminal accepts `L0799`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0799Term : pCheckTerm L0799W L0799Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0799TermPos : ∀ x ∈ L0799Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0799Ctx) L0799W_le L0799W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0799Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0799Shape pshapes_len)
    L0799Shape hpos hfoldPS L0799Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0799Bank {x : Fin 6 → ℝ} (hx : x ∈ L0799Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0799TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
