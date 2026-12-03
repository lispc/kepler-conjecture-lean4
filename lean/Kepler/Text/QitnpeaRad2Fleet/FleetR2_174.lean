/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_174 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2784 -/

def L2784Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2784Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2784Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2784Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2784Cert : NLICert6 := mkRad2Cert L2784Lo L2784Hi L2784Cq L2784Wq

def L2784W : Fin 6 → PInt := rad2W L2784Cert

theorem L2784W_le : ∀ i, (L2784Cert.wq i).toQ ≤ (L2784W i).toQ := rad2W_le _

theorem L2784W_nonneg : ∀ i, 0 ≤ (L2784Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2784Wq i).toQ := by fin_cases i <;> norm_num [L2784Wq, QR.toQ]
  exact h

theorem L2784Shape : L2784Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2784Hlo : ∀ i, ((L2784Lo i).toQ : ℝ) ≤ ((L2784Cq i).toQ : ℝ) := by
  intro i
  have h : (L2784Lo i).toQ ≤ (L2784Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2784Hhi : ∀ i, ((L2784Cq i).toQ : ℝ) ≤ ((L2784Hi i).toQ : ℝ) := by
  intro i
  have h : (L2784Cq i).toQ ≤ (L2784Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2784Hwlo : ∀ i, ((L2784Cq i).toQ : ℝ) - ((L2784Lo i).toQ : ℝ) ≤ ((L2784Wq i).toQ : ℝ) := by
  intro i
  have h : (L2784Cq i).toQ - (L2784Lo i).toQ ≤ (L2784Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2784Hwhi : ∀ i, ((L2784Hi i).toQ : ℝ) - ((L2784Cq i).toQ : ℝ) ≤ ((L2784Wq i).toQ : ℝ) := by
  intro i
  have h : (L2784Hi i).toQ - (L2784Cq i).toQ ≤ (L2784Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2784Ctx : NLCtx L2784Cert :=
  mkCtx L2784Cert L2784Hlo L2784Hhi L2784Hwlo L2784Hwhi

/-- **The packed terminal accepts `L2784`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2784Term : pCheckTerm L2784W L2784Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2784TermPos : ∀ x ∈ L2784Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2784Ctx) L2784W_le L2784W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2784Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2784Shape pshapes_len)
    L2784Shape hpos hfoldPS L2784Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2784Bank {x : Fin 6 → ℝ} (hx : x ∈ L2784Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2784TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2785 -/

def L2785Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2785Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2785Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2785Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2785Cert : NLICert6 := mkRad2Cert L2785Lo L2785Hi L2785Cq L2785Wq

def L2785W : Fin 6 → PInt := rad2W L2785Cert

theorem L2785W_le : ∀ i, (L2785Cert.wq i).toQ ≤ (L2785W i).toQ := rad2W_le _

theorem L2785W_nonneg : ∀ i, 0 ≤ (L2785Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2785Wq i).toQ := by fin_cases i <;> norm_num [L2785Wq, QR.toQ]
  exact h

theorem L2785Shape : L2785Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2785Hlo : ∀ i, ((L2785Lo i).toQ : ℝ) ≤ ((L2785Cq i).toQ : ℝ) := by
  intro i
  have h : (L2785Lo i).toQ ≤ (L2785Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2785Hhi : ∀ i, ((L2785Cq i).toQ : ℝ) ≤ ((L2785Hi i).toQ : ℝ) := by
  intro i
  have h : (L2785Cq i).toQ ≤ (L2785Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2785Hwlo : ∀ i, ((L2785Cq i).toQ : ℝ) - ((L2785Lo i).toQ : ℝ) ≤ ((L2785Wq i).toQ : ℝ) := by
  intro i
  have h : (L2785Cq i).toQ - (L2785Lo i).toQ ≤ (L2785Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2785Hwhi : ∀ i, ((L2785Hi i).toQ : ℝ) - ((L2785Cq i).toQ : ℝ) ≤ ((L2785Wq i).toQ : ℝ) := by
  intro i
  have h : (L2785Hi i).toQ - (L2785Cq i).toQ ≤ (L2785Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2785Ctx : NLCtx L2785Cert :=
  mkCtx L2785Cert L2785Hlo L2785Hhi L2785Hwlo L2785Hwhi

/-- **The packed terminal accepts `L2785`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2785Term : pCheckTerm L2785W L2785Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2785TermPos : ∀ x ∈ L2785Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2785Ctx) L2785W_le L2785W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2785Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2785Shape pshapes_len)
    L2785Shape hpos hfoldPS L2785Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2785Bank {x : Fin 6 → ℝ} (hx : x ∈ L2785Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2785TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2786 -/

def L2786Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2786Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2786Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2786Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2786Cert : NLICert6 := mkRad2Cert L2786Lo L2786Hi L2786Cq L2786Wq

def L2786W : Fin 6 → PInt := rad2W L2786Cert

theorem L2786W_le : ∀ i, (L2786Cert.wq i).toQ ≤ (L2786W i).toQ := rad2W_le _

theorem L2786W_nonneg : ∀ i, 0 ≤ (L2786Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2786Wq i).toQ := by fin_cases i <;> norm_num [L2786Wq, QR.toQ]
  exact h

theorem L2786Shape : L2786Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2786Hlo : ∀ i, ((L2786Lo i).toQ : ℝ) ≤ ((L2786Cq i).toQ : ℝ) := by
  intro i
  have h : (L2786Lo i).toQ ≤ (L2786Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2786Hhi : ∀ i, ((L2786Cq i).toQ : ℝ) ≤ ((L2786Hi i).toQ : ℝ) := by
  intro i
  have h : (L2786Cq i).toQ ≤ (L2786Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2786Hwlo : ∀ i, ((L2786Cq i).toQ : ℝ) - ((L2786Lo i).toQ : ℝ) ≤ ((L2786Wq i).toQ : ℝ) := by
  intro i
  have h : (L2786Cq i).toQ - (L2786Lo i).toQ ≤ (L2786Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2786Hwhi : ∀ i, ((L2786Hi i).toQ : ℝ) - ((L2786Cq i).toQ : ℝ) ≤ ((L2786Wq i).toQ : ℝ) := by
  intro i
  have h : (L2786Hi i).toQ - (L2786Cq i).toQ ≤ (L2786Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2786Ctx : NLCtx L2786Cert :=
  mkCtx L2786Cert L2786Hlo L2786Hhi L2786Hwlo L2786Hwhi

/-- **The packed terminal accepts `L2786`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2786Term : pCheckTerm L2786W L2786Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2786TermPos : ∀ x ∈ L2786Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2786Ctx) L2786W_le L2786W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2786Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2786Shape pshapes_len)
    L2786Shape hpos hfoldPS L2786Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2786Bank {x : Fin 6 → ℝ} (hx : x ∈ L2786Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2786TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2787 -/

def L2787Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2787Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2787Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L2787Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2787Cert : NLICert6 := mkRad2Cert L2787Lo L2787Hi L2787Cq L2787Wq

def L2787W : Fin 6 → PInt := rad2W L2787Cert

theorem L2787W_le : ∀ i, (L2787Cert.wq i).toQ ≤ (L2787W i).toQ := rad2W_le _

theorem L2787W_nonneg : ∀ i, 0 ≤ (L2787Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2787Wq i).toQ := by fin_cases i <;> norm_num [L2787Wq, QR.toQ]
  exact h

theorem L2787Shape : L2787Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2787Hlo : ∀ i, ((L2787Lo i).toQ : ℝ) ≤ ((L2787Cq i).toQ : ℝ) := by
  intro i
  have h : (L2787Lo i).toQ ≤ (L2787Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2787Hhi : ∀ i, ((L2787Cq i).toQ : ℝ) ≤ ((L2787Hi i).toQ : ℝ) := by
  intro i
  have h : (L2787Cq i).toQ ≤ (L2787Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2787Hwlo : ∀ i, ((L2787Cq i).toQ : ℝ) - ((L2787Lo i).toQ : ℝ) ≤ ((L2787Wq i).toQ : ℝ) := by
  intro i
  have h : (L2787Cq i).toQ - (L2787Lo i).toQ ≤ (L2787Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2787Hwhi : ∀ i, ((L2787Hi i).toQ : ℝ) - ((L2787Cq i).toQ : ℝ) ≤ ((L2787Wq i).toQ : ℝ) := by
  intro i
  have h : (L2787Hi i).toQ - (L2787Cq i).toQ ≤ (L2787Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2787Ctx : NLCtx L2787Cert :=
  mkCtx L2787Cert L2787Hlo L2787Hhi L2787Hwlo L2787Hwhi

/-- **The packed terminal accepts `L2787`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2787Term : pCheckTerm L2787W L2787Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2787TermPos : ∀ x ∈ L2787Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2787Ctx) L2787W_le L2787W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2787Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2787Shape pshapes_len)
    L2787Shape hpos hfoldPS L2787Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2787Bank {x : Fin 6 → ℝ} (hx : x ∈ L2787Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2787TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2788 -/

def L2788Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2788Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2788Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L2788Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2788Cert : NLICert6 := mkRad2Cert L2788Lo L2788Hi L2788Cq L2788Wq

def L2788W : Fin 6 → PInt := rad2W L2788Cert

theorem L2788W_le : ∀ i, (L2788Cert.wq i).toQ ≤ (L2788W i).toQ := rad2W_le _

theorem L2788W_nonneg : ∀ i, 0 ≤ (L2788Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2788Wq i).toQ := by fin_cases i <;> norm_num [L2788Wq, QR.toQ]
  exact h

theorem L2788Shape : L2788Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2788Hlo : ∀ i, ((L2788Lo i).toQ : ℝ) ≤ ((L2788Cq i).toQ : ℝ) := by
  intro i
  have h : (L2788Lo i).toQ ≤ (L2788Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2788Hhi : ∀ i, ((L2788Cq i).toQ : ℝ) ≤ ((L2788Hi i).toQ : ℝ) := by
  intro i
  have h : (L2788Cq i).toQ ≤ (L2788Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2788Hwlo : ∀ i, ((L2788Cq i).toQ : ℝ) - ((L2788Lo i).toQ : ℝ) ≤ ((L2788Wq i).toQ : ℝ) := by
  intro i
  have h : (L2788Cq i).toQ - (L2788Lo i).toQ ≤ (L2788Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2788Hwhi : ∀ i, ((L2788Hi i).toQ : ℝ) - ((L2788Cq i).toQ : ℝ) ≤ ((L2788Wq i).toQ : ℝ) := by
  intro i
  have h : (L2788Hi i).toQ - (L2788Cq i).toQ ≤ (L2788Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2788Ctx : NLCtx L2788Cert :=
  mkCtx L2788Cert L2788Hlo L2788Hhi L2788Hwlo L2788Hwhi

/-- **The packed terminal accepts `L2788`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2788Term : pCheckTerm L2788W L2788Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2788TermPos : ∀ x ∈ L2788Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2788Ctx) L2788W_le L2788W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2788Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2788Shape pshapes_len)
    L2788Shape hpos hfoldPS L2788Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2788Bank {x : Fin 6 → ℝ} (hx : x ∈ L2788Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2788TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2789 -/

def L2789Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2789Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2789Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L2789Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2789Cert : NLICert6 := mkRad2Cert L2789Lo L2789Hi L2789Cq L2789Wq

def L2789W : Fin 6 → PInt := rad2W L2789Cert

theorem L2789W_le : ∀ i, (L2789Cert.wq i).toQ ≤ (L2789W i).toQ := rad2W_le _

theorem L2789W_nonneg : ∀ i, 0 ≤ (L2789Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2789Wq i).toQ := by fin_cases i <;> norm_num [L2789Wq, QR.toQ]
  exact h

theorem L2789Shape : L2789Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2789Hlo : ∀ i, ((L2789Lo i).toQ : ℝ) ≤ ((L2789Cq i).toQ : ℝ) := by
  intro i
  have h : (L2789Lo i).toQ ≤ (L2789Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2789Hhi : ∀ i, ((L2789Cq i).toQ : ℝ) ≤ ((L2789Hi i).toQ : ℝ) := by
  intro i
  have h : (L2789Cq i).toQ ≤ (L2789Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2789Hwlo : ∀ i, ((L2789Cq i).toQ : ℝ) - ((L2789Lo i).toQ : ℝ) ≤ ((L2789Wq i).toQ : ℝ) := by
  intro i
  have h : (L2789Cq i).toQ - (L2789Lo i).toQ ≤ (L2789Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2789Hwhi : ∀ i, ((L2789Hi i).toQ : ℝ) - ((L2789Cq i).toQ : ℝ) ≤ ((L2789Wq i).toQ : ℝ) := by
  intro i
  have h : (L2789Hi i).toQ - (L2789Cq i).toQ ≤ (L2789Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2789Ctx : NLCtx L2789Cert :=
  mkCtx L2789Cert L2789Hlo L2789Hhi L2789Hwlo L2789Hwhi

/-- **The packed terminal accepts `L2789`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2789Term : pCheckTerm L2789W L2789Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2789TermPos : ∀ x ∈ L2789Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2789Ctx) L2789W_le L2789W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2789Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2789Shape pshapes_len)
    L2789Shape hpos hfoldPS L2789Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2789Bank {x : Fin 6 → ℝ} (hx : x ∈ L2789Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2789TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2790 -/

def L2790Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2790Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2790Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L2790Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2790Cert : NLICert6 := mkRad2Cert L2790Lo L2790Hi L2790Cq L2790Wq

def L2790W : Fin 6 → PInt := rad2W L2790Cert

theorem L2790W_le : ∀ i, (L2790Cert.wq i).toQ ≤ (L2790W i).toQ := rad2W_le _

theorem L2790W_nonneg : ∀ i, 0 ≤ (L2790Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2790Wq i).toQ := by fin_cases i <;> norm_num [L2790Wq, QR.toQ]
  exact h

theorem L2790Shape : L2790Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2790Hlo : ∀ i, ((L2790Lo i).toQ : ℝ) ≤ ((L2790Cq i).toQ : ℝ) := by
  intro i
  have h : (L2790Lo i).toQ ≤ (L2790Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2790Hhi : ∀ i, ((L2790Cq i).toQ : ℝ) ≤ ((L2790Hi i).toQ : ℝ) := by
  intro i
  have h : (L2790Cq i).toQ ≤ (L2790Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2790Hwlo : ∀ i, ((L2790Cq i).toQ : ℝ) - ((L2790Lo i).toQ : ℝ) ≤ ((L2790Wq i).toQ : ℝ) := by
  intro i
  have h : (L2790Cq i).toQ - (L2790Lo i).toQ ≤ (L2790Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2790Hwhi : ∀ i, ((L2790Hi i).toQ : ℝ) - ((L2790Cq i).toQ : ℝ) ≤ ((L2790Wq i).toQ : ℝ) := by
  intro i
  have h : (L2790Hi i).toQ - (L2790Cq i).toQ ≤ (L2790Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2790Ctx : NLCtx L2790Cert :=
  mkCtx L2790Cert L2790Hlo L2790Hhi L2790Hwlo L2790Hwhi

/-- **The packed terminal accepts `L2790`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2790Term : pCheckTerm L2790W L2790Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2790TermPos : ∀ x ∈ L2790Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2790Ctx) L2790W_le L2790W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2790Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2790Shape pshapes_len)
    L2790Shape hpos hfoldPS L2790Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2790Bank {x : Fin 6 → ℝ} (hx : x ∈ L2790Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2790TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2791 -/

def L2791Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2791Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2791Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2791Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2791Cert : NLICert6 := mkRad2Cert L2791Lo L2791Hi L2791Cq L2791Wq

def L2791W : Fin 6 → PInt := rad2W L2791Cert

theorem L2791W_le : ∀ i, (L2791Cert.wq i).toQ ≤ (L2791W i).toQ := rad2W_le _

theorem L2791W_nonneg : ∀ i, 0 ≤ (L2791Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2791Wq i).toQ := by fin_cases i <;> norm_num [L2791Wq, QR.toQ]
  exact h

theorem L2791Shape : L2791Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2791Hlo : ∀ i, ((L2791Lo i).toQ : ℝ) ≤ ((L2791Cq i).toQ : ℝ) := by
  intro i
  have h : (L2791Lo i).toQ ≤ (L2791Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2791Hhi : ∀ i, ((L2791Cq i).toQ : ℝ) ≤ ((L2791Hi i).toQ : ℝ) := by
  intro i
  have h : (L2791Cq i).toQ ≤ (L2791Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2791Hwlo : ∀ i, ((L2791Cq i).toQ : ℝ) - ((L2791Lo i).toQ : ℝ) ≤ ((L2791Wq i).toQ : ℝ) := by
  intro i
  have h : (L2791Cq i).toQ - (L2791Lo i).toQ ≤ (L2791Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2791Hwhi : ∀ i, ((L2791Hi i).toQ : ℝ) - ((L2791Cq i).toQ : ℝ) ≤ ((L2791Wq i).toQ : ℝ) := by
  intro i
  have h : (L2791Hi i).toQ - (L2791Cq i).toQ ≤ (L2791Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2791Ctx : NLCtx L2791Cert :=
  mkCtx L2791Cert L2791Hlo L2791Hhi L2791Hwlo L2791Hwhi

/-- **The packed terminal accepts `L2791`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2791Term : pCheckTerm L2791W L2791Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2791TermPos : ∀ x ∈ L2791Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2791Ctx) L2791W_le L2791W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2791Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2791Shape pshapes_len)
    L2791Shape hpos hfoldPS L2791Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2791Bank {x : Fin 6 → ℝ} (hx : x ∈ L2791Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2791TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2792 -/

def L2792Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2792Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2792Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2792Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2792Cert : NLICert6 := mkRad2Cert L2792Lo L2792Hi L2792Cq L2792Wq

def L2792W : Fin 6 → PInt := rad2W L2792Cert

theorem L2792W_le : ∀ i, (L2792Cert.wq i).toQ ≤ (L2792W i).toQ := rad2W_le _

theorem L2792W_nonneg : ∀ i, 0 ≤ (L2792Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2792Wq i).toQ := by fin_cases i <;> norm_num [L2792Wq, QR.toQ]
  exact h

theorem L2792Shape : L2792Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2792Hlo : ∀ i, ((L2792Lo i).toQ : ℝ) ≤ ((L2792Cq i).toQ : ℝ) := by
  intro i
  have h : (L2792Lo i).toQ ≤ (L2792Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2792Hhi : ∀ i, ((L2792Cq i).toQ : ℝ) ≤ ((L2792Hi i).toQ : ℝ) := by
  intro i
  have h : (L2792Cq i).toQ ≤ (L2792Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2792Hwlo : ∀ i, ((L2792Cq i).toQ : ℝ) - ((L2792Lo i).toQ : ℝ) ≤ ((L2792Wq i).toQ : ℝ) := by
  intro i
  have h : (L2792Cq i).toQ - (L2792Lo i).toQ ≤ (L2792Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2792Hwhi : ∀ i, ((L2792Hi i).toQ : ℝ) - ((L2792Cq i).toQ : ℝ) ≤ ((L2792Wq i).toQ : ℝ) := by
  intro i
  have h : (L2792Hi i).toQ - (L2792Cq i).toQ ≤ (L2792Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2792Ctx : NLCtx L2792Cert :=
  mkCtx L2792Cert L2792Hlo L2792Hhi L2792Hwlo L2792Hwhi

/-- **The packed terminal accepts `L2792`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2792Term : pCheckTerm L2792W L2792Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2792TermPos : ∀ x ∈ L2792Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2792Ctx) L2792W_le L2792W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2792Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2792Shape pshapes_len)
    L2792Shape hpos hfoldPS L2792Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2792Bank {x : Fin 6 → ℝ} (hx : x ∈ L2792Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2792TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2793 -/

def L2793Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2793Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2793Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2793Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2793Cert : NLICert6 := mkRad2Cert L2793Lo L2793Hi L2793Cq L2793Wq

def L2793W : Fin 6 → PInt := rad2W L2793Cert

theorem L2793W_le : ∀ i, (L2793Cert.wq i).toQ ≤ (L2793W i).toQ := rad2W_le _

theorem L2793W_nonneg : ∀ i, 0 ≤ (L2793Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2793Wq i).toQ := by fin_cases i <;> norm_num [L2793Wq, QR.toQ]
  exact h

theorem L2793Shape : L2793Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2793Hlo : ∀ i, ((L2793Lo i).toQ : ℝ) ≤ ((L2793Cq i).toQ : ℝ) := by
  intro i
  have h : (L2793Lo i).toQ ≤ (L2793Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2793Hhi : ∀ i, ((L2793Cq i).toQ : ℝ) ≤ ((L2793Hi i).toQ : ℝ) := by
  intro i
  have h : (L2793Cq i).toQ ≤ (L2793Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2793Hwlo : ∀ i, ((L2793Cq i).toQ : ℝ) - ((L2793Lo i).toQ : ℝ) ≤ ((L2793Wq i).toQ : ℝ) := by
  intro i
  have h : (L2793Cq i).toQ - (L2793Lo i).toQ ≤ (L2793Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2793Hwhi : ∀ i, ((L2793Hi i).toQ : ℝ) - ((L2793Cq i).toQ : ℝ) ≤ ((L2793Wq i).toQ : ℝ) := by
  intro i
  have h : (L2793Hi i).toQ - (L2793Cq i).toQ ≤ (L2793Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2793Ctx : NLCtx L2793Cert :=
  mkCtx L2793Cert L2793Hlo L2793Hhi L2793Hwlo L2793Hwhi

/-- **The packed terminal accepts `L2793`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2793Term : pCheckTerm L2793W L2793Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2793TermPos : ∀ x ∈ L2793Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2793Ctx) L2793W_le L2793W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2793Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2793Shape pshapes_len)
    L2793Shape hpos hfoldPS L2793Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2793Bank {x : Fin 6 → ℝ} (hx : x ∈ L2793Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2793TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2794 -/

def L2794Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2794Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2794Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2794Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2794Cert : NLICert6 := mkRad2Cert L2794Lo L2794Hi L2794Cq L2794Wq

def L2794W : Fin 6 → PInt := rad2W L2794Cert

theorem L2794W_le : ∀ i, (L2794Cert.wq i).toQ ≤ (L2794W i).toQ := rad2W_le _

theorem L2794W_nonneg : ∀ i, 0 ≤ (L2794Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2794Wq i).toQ := by fin_cases i <;> norm_num [L2794Wq, QR.toQ]
  exact h

theorem L2794Shape : L2794Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2794Hlo : ∀ i, ((L2794Lo i).toQ : ℝ) ≤ ((L2794Cq i).toQ : ℝ) := by
  intro i
  have h : (L2794Lo i).toQ ≤ (L2794Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2794Hhi : ∀ i, ((L2794Cq i).toQ : ℝ) ≤ ((L2794Hi i).toQ : ℝ) := by
  intro i
  have h : (L2794Cq i).toQ ≤ (L2794Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2794Hwlo : ∀ i, ((L2794Cq i).toQ : ℝ) - ((L2794Lo i).toQ : ℝ) ≤ ((L2794Wq i).toQ : ℝ) := by
  intro i
  have h : (L2794Cq i).toQ - (L2794Lo i).toQ ≤ (L2794Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2794Hwhi : ∀ i, ((L2794Hi i).toQ : ℝ) - ((L2794Cq i).toQ : ℝ) ≤ ((L2794Wq i).toQ : ℝ) := by
  intro i
  have h : (L2794Hi i).toQ - (L2794Cq i).toQ ≤ (L2794Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2794Ctx : NLCtx L2794Cert :=
  mkCtx L2794Cert L2794Hlo L2794Hhi L2794Hwlo L2794Hwhi

/-- **The packed terminal accepts `L2794`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2794Term : pCheckTerm L2794W L2794Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2794TermPos : ∀ x ∈ L2794Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2794Ctx) L2794W_le L2794W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2794Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2794Shape pshapes_len)
    L2794Shape hpos hfoldPS L2794Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2794Bank {x : Fin 6 → ℝ} (hx : x ∈ L2794Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2794TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2795 -/

def L2795Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2795Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2795Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2795Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2795Cert : NLICert6 := mkRad2Cert L2795Lo L2795Hi L2795Cq L2795Wq

def L2795W : Fin 6 → PInt := rad2W L2795Cert

theorem L2795W_le : ∀ i, (L2795Cert.wq i).toQ ≤ (L2795W i).toQ := rad2W_le _

theorem L2795W_nonneg : ∀ i, 0 ≤ (L2795Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2795Wq i).toQ := by fin_cases i <;> norm_num [L2795Wq, QR.toQ]
  exact h

theorem L2795Shape : L2795Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2795Hlo : ∀ i, ((L2795Lo i).toQ : ℝ) ≤ ((L2795Cq i).toQ : ℝ) := by
  intro i
  have h : (L2795Lo i).toQ ≤ (L2795Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2795Hhi : ∀ i, ((L2795Cq i).toQ : ℝ) ≤ ((L2795Hi i).toQ : ℝ) := by
  intro i
  have h : (L2795Cq i).toQ ≤ (L2795Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2795Hwlo : ∀ i, ((L2795Cq i).toQ : ℝ) - ((L2795Lo i).toQ : ℝ) ≤ ((L2795Wq i).toQ : ℝ) := by
  intro i
  have h : (L2795Cq i).toQ - (L2795Lo i).toQ ≤ (L2795Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2795Hwhi : ∀ i, ((L2795Hi i).toQ : ℝ) - ((L2795Cq i).toQ : ℝ) ≤ ((L2795Wq i).toQ : ℝ) := by
  intro i
  have h : (L2795Hi i).toQ - (L2795Cq i).toQ ≤ (L2795Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2795Ctx : NLCtx L2795Cert :=
  mkCtx L2795Cert L2795Hlo L2795Hhi L2795Hwlo L2795Hwhi

/-- **The packed terminal accepts `L2795`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2795Term : pCheckTerm L2795W L2795Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2795TermPos : ∀ x ∈ L2795Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2795Ctx) L2795W_le L2795W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2795Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2795Shape pshapes_len)
    L2795Shape hpos hfoldPS L2795Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2795Bank {x : Fin 6 → ℝ} (hx : x ∈ L2795Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2795TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2796 -/

def L2796Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2796Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2796Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2796Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2796Cert : NLICert6 := mkRad2Cert L2796Lo L2796Hi L2796Cq L2796Wq

def L2796W : Fin 6 → PInt := rad2W L2796Cert

theorem L2796W_le : ∀ i, (L2796Cert.wq i).toQ ≤ (L2796W i).toQ := rad2W_le _

theorem L2796W_nonneg : ∀ i, 0 ≤ (L2796Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2796Wq i).toQ := by fin_cases i <;> norm_num [L2796Wq, QR.toQ]
  exact h

theorem L2796Shape : L2796Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2796Hlo : ∀ i, ((L2796Lo i).toQ : ℝ) ≤ ((L2796Cq i).toQ : ℝ) := by
  intro i
  have h : (L2796Lo i).toQ ≤ (L2796Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2796Hhi : ∀ i, ((L2796Cq i).toQ : ℝ) ≤ ((L2796Hi i).toQ : ℝ) := by
  intro i
  have h : (L2796Cq i).toQ ≤ (L2796Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2796Hwlo : ∀ i, ((L2796Cq i).toQ : ℝ) - ((L2796Lo i).toQ : ℝ) ≤ ((L2796Wq i).toQ : ℝ) := by
  intro i
  have h : (L2796Cq i).toQ - (L2796Lo i).toQ ≤ (L2796Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2796Hwhi : ∀ i, ((L2796Hi i).toQ : ℝ) - ((L2796Cq i).toQ : ℝ) ≤ ((L2796Wq i).toQ : ℝ) := by
  intro i
  have h : (L2796Hi i).toQ - (L2796Cq i).toQ ≤ (L2796Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2796Ctx : NLCtx L2796Cert :=
  mkCtx L2796Cert L2796Hlo L2796Hhi L2796Hwlo L2796Hwhi

/-- **The packed terminal accepts `L2796`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2796Term : pCheckTerm L2796W L2796Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2796TermPos : ∀ x ∈ L2796Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2796Ctx) L2796W_le L2796W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2796Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2796Shape pshapes_len)
    L2796Shape hpos hfoldPS L2796Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2796Bank {x : Fin 6 → ℝ} (hx : x ∈ L2796Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2796TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2797 -/

def L2797Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2797Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2797Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2797Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2797Cert : NLICert6 := mkRad2Cert L2797Lo L2797Hi L2797Cq L2797Wq

def L2797W : Fin 6 → PInt := rad2W L2797Cert

theorem L2797W_le : ∀ i, (L2797Cert.wq i).toQ ≤ (L2797W i).toQ := rad2W_le _

theorem L2797W_nonneg : ∀ i, 0 ≤ (L2797Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2797Wq i).toQ := by fin_cases i <;> norm_num [L2797Wq, QR.toQ]
  exact h

theorem L2797Shape : L2797Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2797Hlo : ∀ i, ((L2797Lo i).toQ : ℝ) ≤ ((L2797Cq i).toQ : ℝ) := by
  intro i
  have h : (L2797Lo i).toQ ≤ (L2797Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2797Hhi : ∀ i, ((L2797Cq i).toQ : ℝ) ≤ ((L2797Hi i).toQ : ℝ) := by
  intro i
  have h : (L2797Cq i).toQ ≤ (L2797Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2797Hwlo : ∀ i, ((L2797Cq i).toQ : ℝ) - ((L2797Lo i).toQ : ℝ) ≤ ((L2797Wq i).toQ : ℝ) := by
  intro i
  have h : (L2797Cq i).toQ - (L2797Lo i).toQ ≤ (L2797Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2797Hwhi : ∀ i, ((L2797Hi i).toQ : ℝ) - ((L2797Cq i).toQ : ℝ) ≤ ((L2797Wq i).toQ : ℝ) := by
  intro i
  have h : (L2797Hi i).toQ - (L2797Cq i).toQ ≤ (L2797Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2797Ctx : NLCtx L2797Cert :=
  mkCtx L2797Cert L2797Hlo L2797Hhi L2797Hwlo L2797Hwhi

/-- **The packed terminal accepts `L2797`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2797Term : pCheckTerm L2797W L2797Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2797TermPos : ∀ x ∈ L2797Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2797Ctx) L2797W_le L2797W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2797Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2797Shape pshapes_len)
    L2797Shape hpos hfoldPS L2797Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2797Bank {x : Fin 6 → ℝ} (hx : x ∈ L2797Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2797TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2798 -/

def L2798Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2798Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2798Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2798Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2798Cert : NLICert6 := mkRad2Cert L2798Lo L2798Hi L2798Cq L2798Wq

def L2798W : Fin 6 → PInt := rad2W L2798Cert

theorem L2798W_le : ∀ i, (L2798Cert.wq i).toQ ≤ (L2798W i).toQ := rad2W_le _

theorem L2798W_nonneg : ∀ i, 0 ≤ (L2798Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2798Wq i).toQ := by fin_cases i <;> norm_num [L2798Wq, QR.toQ]
  exact h

theorem L2798Shape : L2798Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2798Hlo : ∀ i, ((L2798Lo i).toQ : ℝ) ≤ ((L2798Cq i).toQ : ℝ) := by
  intro i
  have h : (L2798Lo i).toQ ≤ (L2798Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2798Hhi : ∀ i, ((L2798Cq i).toQ : ℝ) ≤ ((L2798Hi i).toQ : ℝ) := by
  intro i
  have h : (L2798Cq i).toQ ≤ (L2798Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2798Hwlo : ∀ i, ((L2798Cq i).toQ : ℝ) - ((L2798Lo i).toQ : ℝ) ≤ ((L2798Wq i).toQ : ℝ) := by
  intro i
  have h : (L2798Cq i).toQ - (L2798Lo i).toQ ≤ (L2798Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2798Hwhi : ∀ i, ((L2798Hi i).toQ : ℝ) - ((L2798Cq i).toQ : ℝ) ≤ ((L2798Wq i).toQ : ℝ) := by
  intro i
  have h : (L2798Hi i).toQ - (L2798Cq i).toQ ≤ (L2798Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2798Ctx : NLCtx L2798Cert :=
  mkCtx L2798Cert L2798Hlo L2798Hhi L2798Hwlo L2798Hwhi

/-- **The packed terminal accepts `L2798`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2798Term : pCheckTerm L2798W L2798Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2798TermPos : ∀ x ∈ L2798Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2798Ctx) L2798W_le L2798W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2798Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2798Shape pshapes_len)
    L2798Shape hpos hfoldPS L2798Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2798Bank {x : Fin 6 → ℝ} (hx : x ∈ L2798Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2798TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2799 -/

def L2799Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2799Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2799Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L2799Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2799Cert : NLICert6 := mkRad2Cert L2799Lo L2799Hi L2799Cq L2799Wq

def L2799W : Fin 6 → PInt := rad2W L2799Cert

theorem L2799W_le : ∀ i, (L2799Cert.wq i).toQ ≤ (L2799W i).toQ := rad2W_le _

theorem L2799W_nonneg : ∀ i, 0 ≤ (L2799Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2799Wq i).toQ := by fin_cases i <;> norm_num [L2799Wq, QR.toQ]
  exact h

theorem L2799Shape : L2799Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2799Hlo : ∀ i, ((L2799Lo i).toQ : ℝ) ≤ ((L2799Cq i).toQ : ℝ) := by
  intro i
  have h : (L2799Lo i).toQ ≤ (L2799Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2799Hhi : ∀ i, ((L2799Cq i).toQ : ℝ) ≤ ((L2799Hi i).toQ : ℝ) := by
  intro i
  have h : (L2799Cq i).toQ ≤ (L2799Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2799Hwlo : ∀ i, ((L2799Cq i).toQ : ℝ) - ((L2799Lo i).toQ : ℝ) ≤ ((L2799Wq i).toQ : ℝ) := by
  intro i
  have h : (L2799Cq i).toQ - (L2799Lo i).toQ ≤ (L2799Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2799Hwhi : ∀ i, ((L2799Hi i).toQ : ℝ) - ((L2799Cq i).toQ : ℝ) ≤ ((L2799Wq i).toQ : ℝ) := by
  intro i
  have h : (L2799Hi i).toQ - (L2799Cq i).toQ ≤ (L2799Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2799Ctx : NLCtx L2799Cert :=
  mkCtx L2799Cert L2799Hlo L2799Hhi L2799Hwlo L2799Hwhi

/-- **The packed terminal accepts `L2799`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2799Term : pCheckTerm L2799W L2799Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2799TermPos : ∀ x ∈ L2799Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2799Ctx) L2799W_le L2799W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2799Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2799Shape pshapes_len)
    L2799Shape hpos hfoldPS L2799Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2799Bank {x : Fin 6 → ℝ} (hx : x ∈ L2799Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2799TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
