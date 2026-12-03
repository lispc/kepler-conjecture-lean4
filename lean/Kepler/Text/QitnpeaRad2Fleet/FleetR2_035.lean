/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_035 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0560 -/

def L0560Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0560Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0560Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0560Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0560Cert : NLICert6 := mkRad2Cert L0560Lo L0560Hi L0560Cq L0560Wq

def L0560W : Fin 6 → PInt := rad2W L0560Cert

theorem L0560W_le : ∀ i, (L0560Cert.wq i).toQ ≤ (L0560W i).toQ := rad2W_le _

theorem L0560W_nonneg : ∀ i, 0 ≤ (L0560Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0560Wq i).toQ := by fin_cases i <;> norm_num [L0560Wq, QR.toQ]
  exact h

theorem L0560Shape : L0560Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0560Hlo : ∀ i, ((L0560Lo i).toQ : ℝ) ≤ ((L0560Cq i).toQ : ℝ) := by
  intro i
  have h : (L0560Lo i).toQ ≤ (L0560Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0560Hhi : ∀ i, ((L0560Cq i).toQ : ℝ) ≤ ((L0560Hi i).toQ : ℝ) := by
  intro i
  have h : (L0560Cq i).toQ ≤ (L0560Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0560Hwlo : ∀ i, ((L0560Cq i).toQ : ℝ) - ((L0560Lo i).toQ : ℝ) ≤ ((L0560Wq i).toQ : ℝ) := by
  intro i
  have h : (L0560Cq i).toQ - (L0560Lo i).toQ ≤ (L0560Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0560Hwhi : ∀ i, ((L0560Hi i).toQ : ℝ) - ((L0560Cq i).toQ : ℝ) ≤ ((L0560Wq i).toQ : ℝ) := by
  intro i
  have h : (L0560Hi i).toQ - (L0560Cq i).toQ ≤ (L0560Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0560Ctx : NLCtx L0560Cert :=
  mkCtx L0560Cert L0560Hlo L0560Hhi L0560Hwlo L0560Hwhi

/-- **The packed terminal accepts `L0560`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0560Term : pCheckTerm L0560W L0560Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0560TermPos : ∀ x ∈ L0560Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0560Ctx) L0560W_le L0560W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0560Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0560Shape pshapes_len)
    L0560Shape hpos hfoldPS L0560Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0560Bank {x : Fin 6 → ℝ} (hx : x ∈ L0560Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0560TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0561 -/

def L0561Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0561Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0561Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0561Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0561Cert : NLICert6 := mkRad2Cert L0561Lo L0561Hi L0561Cq L0561Wq

def L0561W : Fin 6 → PInt := rad2W L0561Cert

theorem L0561W_le : ∀ i, (L0561Cert.wq i).toQ ≤ (L0561W i).toQ := rad2W_le _

theorem L0561W_nonneg : ∀ i, 0 ≤ (L0561Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0561Wq i).toQ := by fin_cases i <;> norm_num [L0561Wq, QR.toQ]
  exact h

theorem L0561Shape : L0561Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0561Hlo : ∀ i, ((L0561Lo i).toQ : ℝ) ≤ ((L0561Cq i).toQ : ℝ) := by
  intro i
  have h : (L0561Lo i).toQ ≤ (L0561Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0561Hhi : ∀ i, ((L0561Cq i).toQ : ℝ) ≤ ((L0561Hi i).toQ : ℝ) := by
  intro i
  have h : (L0561Cq i).toQ ≤ (L0561Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0561Hwlo : ∀ i, ((L0561Cq i).toQ : ℝ) - ((L0561Lo i).toQ : ℝ) ≤ ((L0561Wq i).toQ : ℝ) := by
  intro i
  have h : (L0561Cq i).toQ - (L0561Lo i).toQ ≤ (L0561Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0561Hwhi : ∀ i, ((L0561Hi i).toQ : ℝ) - ((L0561Cq i).toQ : ℝ) ≤ ((L0561Wq i).toQ : ℝ) := by
  intro i
  have h : (L0561Hi i).toQ - (L0561Cq i).toQ ≤ (L0561Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0561Ctx : NLCtx L0561Cert :=
  mkCtx L0561Cert L0561Hlo L0561Hhi L0561Hwlo L0561Hwhi

/-- **The packed terminal accepts `L0561`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0561Term : pCheckTerm L0561W L0561Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0561TermPos : ∀ x ∈ L0561Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0561Ctx) L0561W_le L0561W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0561Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0561Shape pshapes_len)
    L0561Shape hpos hfoldPS L0561Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0561Bank {x : Fin 6 → ℝ} (hx : x ∈ L0561Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0561TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0562 -/

def L0562Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0562Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0562Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0562Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0562Cert : NLICert6 := mkRad2Cert L0562Lo L0562Hi L0562Cq L0562Wq

def L0562W : Fin 6 → PInt := rad2W L0562Cert

theorem L0562W_le : ∀ i, (L0562Cert.wq i).toQ ≤ (L0562W i).toQ := rad2W_le _

theorem L0562W_nonneg : ∀ i, 0 ≤ (L0562Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0562Wq i).toQ := by fin_cases i <;> norm_num [L0562Wq, QR.toQ]
  exact h

theorem L0562Shape : L0562Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0562Hlo : ∀ i, ((L0562Lo i).toQ : ℝ) ≤ ((L0562Cq i).toQ : ℝ) := by
  intro i
  have h : (L0562Lo i).toQ ≤ (L0562Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0562Hhi : ∀ i, ((L0562Cq i).toQ : ℝ) ≤ ((L0562Hi i).toQ : ℝ) := by
  intro i
  have h : (L0562Cq i).toQ ≤ (L0562Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0562Hwlo : ∀ i, ((L0562Cq i).toQ : ℝ) - ((L0562Lo i).toQ : ℝ) ≤ ((L0562Wq i).toQ : ℝ) := by
  intro i
  have h : (L0562Cq i).toQ - (L0562Lo i).toQ ≤ (L0562Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0562Hwhi : ∀ i, ((L0562Hi i).toQ : ℝ) - ((L0562Cq i).toQ : ℝ) ≤ ((L0562Wq i).toQ : ℝ) := by
  intro i
  have h : (L0562Hi i).toQ - (L0562Cq i).toQ ≤ (L0562Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0562Ctx : NLCtx L0562Cert :=
  mkCtx L0562Cert L0562Hlo L0562Hhi L0562Hwlo L0562Hwhi

/-- **The packed terminal accepts `L0562`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0562Term : pCheckTerm L0562W L0562Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0562TermPos : ∀ x ∈ L0562Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0562Ctx) L0562W_le L0562W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0562Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0562Shape pshapes_len)
    L0562Shape hpos hfoldPS L0562Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0562Bank {x : Fin 6 → ℝ} (hx : x ∈ L0562Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0562TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0563 -/

def L0563Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0563Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0563Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0563Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0563Cert : NLICert6 := mkRad2Cert L0563Lo L0563Hi L0563Cq L0563Wq

def L0563W : Fin 6 → PInt := rad2W L0563Cert

theorem L0563W_le : ∀ i, (L0563Cert.wq i).toQ ≤ (L0563W i).toQ := rad2W_le _

theorem L0563W_nonneg : ∀ i, 0 ≤ (L0563Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0563Wq i).toQ := by fin_cases i <;> norm_num [L0563Wq, QR.toQ]
  exact h

theorem L0563Shape : L0563Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0563Hlo : ∀ i, ((L0563Lo i).toQ : ℝ) ≤ ((L0563Cq i).toQ : ℝ) := by
  intro i
  have h : (L0563Lo i).toQ ≤ (L0563Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0563Hhi : ∀ i, ((L0563Cq i).toQ : ℝ) ≤ ((L0563Hi i).toQ : ℝ) := by
  intro i
  have h : (L0563Cq i).toQ ≤ (L0563Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0563Hwlo : ∀ i, ((L0563Cq i).toQ : ℝ) - ((L0563Lo i).toQ : ℝ) ≤ ((L0563Wq i).toQ : ℝ) := by
  intro i
  have h : (L0563Cq i).toQ - (L0563Lo i).toQ ≤ (L0563Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0563Hwhi : ∀ i, ((L0563Hi i).toQ : ℝ) - ((L0563Cq i).toQ : ℝ) ≤ ((L0563Wq i).toQ : ℝ) := by
  intro i
  have h : (L0563Hi i).toQ - (L0563Cq i).toQ ≤ (L0563Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0563Ctx : NLCtx L0563Cert :=
  mkCtx L0563Cert L0563Hlo L0563Hhi L0563Hwlo L0563Hwhi

/-- **The packed terminal accepts `L0563`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0563Term : pCheckTerm L0563W L0563Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0563TermPos : ∀ x ∈ L0563Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0563Ctx) L0563W_le L0563W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0563Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0563Shape pshapes_len)
    L0563Shape hpos hfoldPS L0563Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0563Bank {x : Fin 6 → ℝ} (hx : x ∈ L0563Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0563TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0564 -/

def L0564Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0564Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0564Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0564Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0564Cert : NLICert6 := mkRad2Cert L0564Lo L0564Hi L0564Cq L0564Wq

def L0564W : Fin 6 → PInt := rad2W L0564Cert

theorem L0564W_le : ∀ i, (L0564Cert.wq i).toQ ≤ (L0564W i).toQ := rad2W_le _

theorem L0564W_nonneg : ∀ i, 0 ≤ (L0564Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0564Wq i).toQ := by fin_cases i <;> norm_num [L0564Wq, QR.toQ]
  exact h

theorem L0564Shape : L0564Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0564Hlo : ∀ i, ((L0564Lo i).toQ : ℝ) ≤ ((L0564Cq i).toQ : ℝ) := by
  intro i
  have h : (L0564Lo i).toQ ≤ (L0564Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0564Hhi : ∀ i, ((L0564Cq i).toQ : ℝ) ≤ ((L0564Hi i).toQ : ℝ) := by
  intro i
  have h : (L0564Cq i).toQ ≤ (L0564Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0564Hwlo : ∀ i, ((L0564Cq i).toQ : ℝ) - ((L0564Lo i).toQ : ℝ) ≤ ((L0564Wq i).toQ : ℝ) := by
  intro i
  have h : (L0564Cq i).toQ - (L0564Lo i).toQ ≤ (L0564Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0564Hwhi : ∀ i, ((L0564Hi i).toQ : ℝ) - ((L0564Cq i).toQ : ℝ) ≤ ((L0564Wq i).toQ : ℝ) := by
  intro i
  have h : (L0564Hi i).toQ - (L0564Cq i).toQ ≤ (L0564Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0564Ctx : NLCtx L0564Cert :=
  mkCtx L0564Cert L0564Hlo L0564Hhi L0564Hwlo L0564Hwhi

/-- **The packed terminal accepts `L0564`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0564Term : pCheckTerm L0564W L0564Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0564TermPos : ∀ x ∈ L0564Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0564Ctx) L0564W_le L0564W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0564Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0564Shape pshapes_len)
    L0564Shape hpos hfoldPS L0564Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0564Bank {x : Fin 6 → ℝ} (hx : x ∈ L0564Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0564TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0565 -/

def L0565Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0565Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0565Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0565Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0565Cert : NLICert6 := mkRad2Cert L0565Lo L0565Hi L0565Cq L0565Wq

def L0565W : Fin 6 → PInt := rad2W L0565Cert

theorem L0565W_le : ∀ i, (L0565Cert.wq i).toQ ≤ (L0565W i).toQ := rad2W_le _

theorem L0565W_nonneg : ∀ i, 0 ≤ (L0565Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0565Wq i).toQ := by fin_cases i <;> norm_num [L0565Wq, QR.toQ]
  exact h

theorem L0565Shape : L0565Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0565Hlo : ∀ i, ((L0565Lo i).toQ : ℝ) ≤ ((L0565Cq i).toQ : ℝ) := by
  intro i
  have h : (L0565Lo i).toQ ≤ (L0565Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0565Hhi : ∀ i, ((L0565Cq i).toQ : ℝ) ≤ ((L0565Hi i).toQ : ℝ) := by
  intro i
  have h : (L0565Cq i).toQ ≤ (L0565Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0565Hwlo : ∀ i, ((L0565Cq i).toQ : ℝ) - ((L0565Lo i).toQ : ℝ) ≤ ((L0565Wq i).toQ : ℝ) := by
  intro i
  have h : (L0565Cq i).toQ - (L0565Lo i).toQ ≤ (L0565Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0565Hwhi : ∀ i, ((L0565Hi i).toQ : ℝ) - ((L0565Cq i).toQ : ℝ) ≤ ((L0565Wq i).toQ : ℝ) := by
  intro i
  have h : (L0565Hi i).toQ - (L0565Cq i).toQ ≤ (L0565Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0565Ctx : NLCtx L0565Cert :=
  mkCtx L0565Cert L0565Hlo L0565Hhi L0565Hwlo L0565Hwhi

/-- **The packed terminal accepts `L0565`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0565Term : pCheckTerm L0565W L0565Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0565TermPos : ∀ x ∈ L0565Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0565Ctx) L0565W_le L0565W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0565Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0565Shape pshapes_len)
    L0565Shape hpos hfoldPS L0565Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0565Bank {x : Fin 6 → ℝ} (hx : x ∈ L0565Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0565TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0566 -/

def L0566Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0566Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0566Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0566Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0566Cert : NLICert6 := mkRad2Cert L0566Lo L0566Hi L0566Cq L0566Wq

def L0566W : Fin 6 → PInt := rad2W L0566Cert

theorem L0566W_le : ∀ i, (L0566Cert.wq i).toQ ≤ (L0566W i).toQ := rad2W_le _

theorem L0566W_nonneg : ∀ i, 0 ≤ (L0566Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0566Wq i).toQ := by fin_cases i <;> norm_num [L0566Wq, QR.toQ]
  exact h

theorem L0566Shape : L0566Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0566Hlo : ∀ i, ((L0566Lo i).toQ : ℝ) ≤ ((L0566Cq i).toQ : ℝ) := by
  intro i
  have h : (L0566Lo i).toQ ≤ (L0566Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0566Hhi : ∀ i, ((L0566Cq i).toQ : ℝ) ≤ ((L0566Hi i).toQ : ℝ) := by
  intro i
  have h : (L0566Cq i).toQ ≤ (L0566Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0566Hwlo : ∀ i, ((L0566Cq i).toQ : ℝ) - ((L0566Lo i).toQ : ℝ) ≤ ((L0566Wq i).toQ : ℝ) := by
  intro i
  have h : (L0566Cq i).toQ - (L0566Lo i).toQ ≤ (L0566Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0566Hwhi : ∀ i, ((L0566Hi i).toQ : ℝ) - ((L0566Cq i).toQ : ℝ) ≤ ((L0566Wq i).toQ : ℝ) := by
  intro i
  have h : (L0566Hi i).toQ - (L0566Cq i).toQ ≤ (L0566Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0566Ctx : NLCtx L0566Cert :=
  mkCtx L0566Cert L0566Hlo L0566Hhi L0566Hwlo L0566Hwhi

/-- **The packed terminal accepts `L0566`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0566Term : pCheckTerm L0566W L0566Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0566TermPos : ∀ x ∈ L0566Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0566Ctx) L0566W_le L0566W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0566Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0566Shape pshapes_len)
    L0566Shape hpos hfoldPS L0566Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0566Bank {x : Fin 6 → ℝ} (hx : x ∈ L0566Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0566TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0567 -/

def L0567Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0567Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0567Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0567Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0567Cert : NLICert6 := mkRad2Cert L0567Lo L0567Hi L0567Cq L0567Wq

def L0567W : Fin 6 → PInt := rad2W L0567Cert

theorem L0567W_le : ∀ i, (L0567Cert.wq i).toQ ≤ (L0567W i).toQ := rad2W_le _

theorem L0567W_nonneg : ∀ i, 0 ≤ (L0567Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0567Wq i).toQ := by fin_cases i <;> norm_num [L0567Wq, QR.toQ]
  exact h

theorem L0567Shape : L0567Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0567Hlo : ∀ i, ((L0567Lo i).toQ : ℝ) ≤ ((L0567Cq i).toQ : ℝ) := by
  intro i
  have h : (L0567Lo i).toQ ≤ (L0567Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0567Hhi : ∀ i, ((L0567Cq i).toQ : ℝ) ≤ ((L0567Hi i).toQ : ℝ) := by
  intro i
  have h : (L0567Cq i).toQ ≤ (L0567Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0567Hwlo : ∀ i, ((L0567Cq i).toQ : ℝ) - ((L0567Lo i).toQ : ℝ) ≤ ((L0567Wq i).toQ : ℝ) := by
  intro i
  have h : (L0567Cq i).toQ - (L0567Lo i).toQ ≤ (L0567Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0567Hwhi : ∀ i, ((L0567Hi i).toQ : ℝ) - ((L0567Cq i).toQ : ℝ) ≤ ((L0567Wq i).toQ : ℝ) := by
  intro i
  have h : (L0567Hi i).toQ - (L0567Cq i).toQ ≤ (L0567Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0567Ctx : NLCtx L0567Cert :=
  mkCtx L0567Cert L0567Hlo L0567Hhi L0567Hwlo L0567Hwhi

/-- **The packed terminal accepts `L0567`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0567Term : pCheckTerm L0567W L0567Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0567TermPos : ∀ x ∈ L0567Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0567Ctx) L0567W_le L0567W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0567Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0567Shape pshapes_len)
    L0567Shape hpos hfoldPS L0567Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0567Bank {x : Fin 6 → ℝ} (hx : x ∈ L0567Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0567TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0568 -/

def L0568Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0568Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0568Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0568Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0568Cert : NLICert6 := mkRad2Cert L0568Lo L0568Hi L0568Cq L0568Wq

def L0568W : Fin 6 → PInt := rad2W L0568Cert

theorem L0568W_le : ∀ i, (L0568Cert.wq i).toQ ≤ (L0568W i).toQ := rad2W_le _

theorem L0568W_nonneg : ∀ i, 0 ≤ (L0568Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0568Wq i).toQ := by fin_cases i <;> norm_num [L0568Wq, QR.toQ]
  exact h

theorem L0568Shape : L0568Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0568Hlo : ∀ i, ((L0568Lo i).toQ : ℝ) ≤ ((L0568Cq i).toQ : ℝ) := by
  intro i
  have h : (L0568Lo i).toQ ≤ (L0568Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0568Hhi : ∀ i, ((L0568Cq i).toQ : ℝ) ≤ ((L0568Hi i).toQ : ℝ) := by
  intro i
  have h : (L0568Cq i).toQ ≤ (L0568Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0568Hwlo : ∀ i, ((L0568Cq i).toQ : ℝ) - ((L0568Lo i).toQ : ℝ) ≤ ((L0568Wq i).toQ : ℝ) := by
  intro i
  have h : (L0568Cq i).toQ - (L0568Lo i).toQ ≤ (L0568Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0568Hwhi : ∀ i, ((L0568Hi i).toQ : ℝ) - ((L0568Cq i).toQ : ℝ) ≤ ((L0568Wq i).toQ : ℝ) := by
  intro i
  have h : (L0568Hi i).toQ - (L0568Cq i).toQ ≤ (L0568Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0568Ctx : NLCtx L0568Cert :=
  mkCtx L0568Cert L0568Hlo L0568Hhi L0568Hwlo L0568Hwhi

/-- **The packed terminal accepts `L0568`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0568Term : pCheckTerm L0568W L0568Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0568TermPos : ∀ x ∈ L0568Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0568Ctx) L0568W_le L0568W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0568Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0568Shape pshapes_len)
    L0568Shape hpos hfoldPS L0568Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0568Bank {x : Fin 6 → ℝ} (hx : x ∈ L0568Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0568TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0569 -/

def L0569Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0569Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0569Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0569Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0569Cert : NLICert6 := mkRad2Cert L0569Lo L0569Hi L0569Cq L0569Wq

def L0569W : Fin 6 → PInt := rad2W L0569Cert

theorem L0569W_le : ∀ i, (L0569Cert.wq i).toQ ≤ (L0569W i).toQ := rad2W_le _

theorem L0569W_nonneg : ∀ i, 0 ≤ (L0569Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0569Wq i).toQ := by fin_cases i <;> norm_num [L0569Wq, QR.toQ]
  exact h

theorem L0569Shape : L0569Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0569Hlo : ∀ i, ((L0569Lo i).toQ : ℝ) ≤ ((L0569Cq i).toQ : ℝ) := by
  intro i
  have h : (L0569Lo i).toQ ≤ (L0569Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0569Hhi : ∀ i, ((L0569Cq i).toQ : ℝ) ≤ ((L0569Hi i).toQ : ℝ) := by
  intro i
  have h : (L0569Cq i).toQ ≤ (L0569Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0569Hwlo : ∀ i, ((L0569Cq i).toQ : ℝ) - ((L0569Lo i).toQ : ℝ) ≤ ((L0569Wq i).toQ : ℝ) := by
  intro i
  have h : (L0569Cq i).toQ - (L0569Lo i).toQ ≤ (L0569Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0569Hwhi : ∀ i, ((L0569Hi i).toQ : ℝ) - ((L0569Cq i).toQ : ℝ) ≤ ((L0569Wq i).toQ : ℝ) := by
  intro i
  have h : (L0569Hi i).toQ - (L0569Cq i).toQ ≤ (L0569Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0569Ctx : NLCtx L0569Cert :=
  mkCtx L0569Cert L0569Hlo L0569Hhi L0569Hwlo L0569Hwhi

/-- **The packed terminal accepts `L0569`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0569Term : pCheckTerm L0569W L0569Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0569TermPos : ∀ x ∈ L0569Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0569Ctx) L0569W_le L0569W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0569Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0569Shape pshapes_len)
    L0569Shape hpos hfoldPS L0569Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0569Bank {x : Fin 6 → ℝ} (hx : x ∈ L0569Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0569TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0570 -/

def L0570Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0570Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0570Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0570Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0570Cert : NLICert6 := mkRad2Cert L0570Lo L0570Hi L0570Cq L0570Wq

def L0570W : Fin 6 → PInt := rad2W L0570Cert

theorem L0570W_le : ∀ i, (L0570Cert.wq i).toQ ≤ (L0570W i).toQ := rad2W_le _

theorem L0570W_nonneg : ∀ i, 0 ≤ (L0570Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0570Wq i).toQ := by fin_cases i <;> norm_num [L0570Wq, QR.toQ]
  exact h

theorem L0570Shape : L0570Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0570Hlo : ∀ i, ((L0570Lo i).toQ : ℝ) ≤ ((L0570Cq i).toQ : ℝ) := by
  intro i
  have h : (L0570Lo i).toQ ≤ (L0570Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0570Hhi : ∀ i, ((L0570Cq i).toQ : ℝ) ≤ ((L0570Hi i).toQ : ℝ) := by
  intro i
  have h : (L0570Cq i).toQ ≤ (L0570Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0570Hwlo : ∀ i, ((L0570Cq i).toQ : ℝ) - ((L0570Lo i).toQ : ℝ) ≤ ((L0570Wq i).toQ : ℝ) := by
  intro i
  have h : (L0570Cq i).toQ - (L0570Lo i).toQ ≤ (L0570Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0570Hwhi : ∀ i, ((L0570Hi i).toQ : ℝ) - ((L0570Cq i).toQ : ℝ) ≤ ((L0570Wq i).toQ : ℝ) := by
  intro i
  have h : (L0570Hi i).toQ - (L0570Cq i).toQ ≤ (L0570Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0570Ctx : NLCtx L0570Cert :=
  mkCtx L0570Cert L0570Hlo L0570Hhi L0570Hwlo L0570Hwhi

/-- **The packed terminal accepts `L0570`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0570Term : pCheckTerm L0570W L0570Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0570TermPos : ∀ x ∈ L0570Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0570Ctx) L0570W_le L0570W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0570Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0570Shape pshapes_len)
    L0570Shape hpos hfoldPS L0570Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0570Bank {x : Fin 6 → ℝ} (hx : x ∈ L0570Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0570TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0571 -/

def L0571Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0571Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0571Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0571Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0571Cert : NLICert6 := mkRad2Cert L0571Lo L0571Hi L0571Cq L0571Wq

def L0571W : Fin 6 → PInt := rad2W L0571Cert

theorem L0571W_le : ∀ i, (L0571Cert.wq i).toQ ≤ (L0571W i).toQ := rad2W_le _

theorem L0571W_nonneg : ∀ i, 0 ≤ (L0571Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0571Wq i).toQ := by fin_cases i <;> norm_num [L0571Wq, QR.toQ]
  exact h

theorem L0571Shape : L0571Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0571Hlo : ∀ i, ((L0571Lo i).toQ : ℝ) ≤ ((L0571Cq i).toQ : ℝ) := by
  intro i
  have h : (L0571Lo i).toQ ≤ (L0571Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0571Hhi : ∀ i, ((L0571Cq i).toQ : ℝ) ≤ ((L0571Hi i).toQ : ℝ) := by
  intro i
  have h : (L0571Cq i).toQ ≤ (L0571Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0571Hwlo : ∀ i, ((L0571Cq i).toQ : ℝ) - ((L0571Lo i).toQ : ℝ) ≤ ((L0571Wq i).toQ : ℝ) := by
  intro i
  have h : (L0571Cq i).toQ - (L0571Lo i).toQ ≤ (L0571Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0571Hwhi : ∀ i, ((L0571Hi i).toQ : ℝ) - ((L0571Cq i).toQ : ℝ) ≤ ((L0571Wq i).toQ : ℝ) := by
  intro i
  have h : (L0571Hi i).toQ - (L0571Cq i).toQ ≤ (L0571Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0571Ctx : NLCtx L0571Cert :=
  mkCtx L0571Cert L0571Hlo L0571Hhi L0571Hwlo L0571Hwhi

/-- **The packed terminal accepts `L0571`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0571Term : pCheckTerm L0571W L0571Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0571TermPos : ∀ x ∈ L0571Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0571Ctx) L0571W_le L0571W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0571Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0571Shape pshapes_len)
    L0571Shape hpos hfoldPS L0571Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0571Bank {x : Fin 6 → ℝ} (hx : x ∈ L0571Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0571TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0572 -/

def L0572Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0572Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0572Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0572Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0572Cert : NLICert6 := mkRad2Cert L0572Lo L0572Hi L0572Cq L0572Wq

def L0572W : Fin 6 → PInt := rad2W L0572Cert

theorem L0572W_le : ∀ i, (L0572Cert.wq i).toQ ≤ (L0572W i).toQ := rad2W_le _

theorem L0572W_nonneg : ∀ i, 0 ≤ (L0572Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0572Wq i).toQ := by fin_cases i <;> norm_num [L0572Wq, QR.toQ]
  exact h

theorem L0572Shape : L0572Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0572Hlo : ∀ i, ((L0572Lo i).toQ : ℝ) ≤ ((L0572Cq i).toQ : ℝ) := by
  intro i
  have h : (L0572Lo i).toQ ≤ (L0572Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0572Hhi : ∀ i, ((L0572Cq i).toQ : ℝ) ≤ ((L0572Hi i).toQ : ℝ) := by
  intro i
  have h : (L0572Cq i).toQ ≤ (L0572Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0572Hwlo : ∀ i, ((L0572Cq i).toQ : ℝ) - ((L0572Lo i).toQ : ℝ) ≤ ((L0572Wq i).toQ : ℝ) := by
  intro i
  have h : (L0572Cq i).toQ - (L0572Lo i).toQ ≤ (L0572Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0572Hwhi : ∀ i, ((L0572Hi i).toQ : ℝ) - ((L0572Cq i).toQ : ℝ) ≤ ((L0572Wq i).toQ : ℝ) := by
  intro i
  have h : (L0572Hi i).toQ - (L0572Cq i).toQ ≤ (L0572Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0572Ctx : NLCtx L0572Cert :=
  mkCtx L0572Cert L0572Hlo L0572Hhi L0572Hwlo L0572Hwhi

/-- **The packed terminal accepts `L0572`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0572Term : pCheckTerm L0572W L0572Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0572TermPos : ∀ x ∈ L0572Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0572Ctx) L0572W_le L0572W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0572Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0572Shape pshapes_len)
    L0572Shape hpos hfoldPS L0572Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0572Bank {x : Fin 6 → ℝ} (hx : x ∈ L0572Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0572TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0573 -/

def L0573Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0573Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0573Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0573Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0573Cert : NLICert6 := mkRad2Cert L0573Lo L0573Hi L0573Cq L0573Wq

def L0573W : Fin 6 → PInt := rad2W L0573Cert

theorem L0573W_le : ∀ i, (L0573Cert.wq i).toQ ≤ (L0573W i).toQ := rad2W_le _

theorem L0573W_nonneg : ∀ i, 0 ≤ (L0573Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0573Wq i).toQ := by fin_cases i <;> norm_num [L0573Wq, QR.toQ]
  exact h

theorem L0573Shape : L0573Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0573Hlo : ∀ i, ((L0573Lo i).toQ : ℝ) ≤ ((L0573Cq i).toQ : ℝ) := by
  intro i
  have h : (L0573Lo i).toQ ≤ (L0573Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0573Hhi : ∀ i, ((L0573Cq i).toQ : ℝ) ≤ ((L0573Hi i).toQ : ℝ) := by
  intro i
  have h : (L0573Cq i).toQ ≤ (L0573Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0573Hwlo : ∀ i, ((L0573Cq i).toQ : ℝ) - ((L0573Lo i).toQ : ℝ) ≤ ((L0573Wq i).toQ : ℝ) := by
  intro i
  have h : (L0573Cq i).toQ - (L0573Lo i).toQ ≤ (L0573Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0573Hwhi : ∀ i, ((L0573Hi i).toQ : ℝ) - ((L0573Cq i).toQ : ℝ) ≤ ((L0573Wq i).toQ : ℝ) := by
  intro i
  have h : (L0573Hi i).toQ - (L0573Cq i).toQ ≤ (L0573Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0573Ctx : NLCtx L0573Cert :=
  mkCtx L0573Cert L0573Hlo L0573Hhi L0573Hwlo L0573Hwhi

/-- **The packed terminal accepts `L0573`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0573Term : pCheckTerm L0573W L0573Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0573TermPos : ∀ x ∈ L0573Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0573Ctx) L0573W_le L0573W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0573Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0573Shape pshapes_len)
    L0573Shape hpos hfoldPS L0573Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0573Bank {x : Fin 6 → ℝ} (hx : x ∈ L0573Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0573TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0574 -/

def L0574Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0574Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0574Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0574Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0574Cert : NLICert6 := mkRad2Cert L0574Lo L0574Hi L0574Cq L0574Wq

def L0574W : Fin 6 → PInt := rad2W L0574Cert

theorem L0574W_le : ∀ i, (L0574Cert.wq i).toQ ≤ (L0574W i).toQ := rad2W_le _

theorem L0574W_nonneg : ∀ i, 0 ≤ (L0574Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0574Wq i).toQ := by fin_cases i <;> norm_num [L0574Wq, QR.toQ]
  exact h

theorem L0574Shape : L0574Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0574Hlo : ∀ i, ((L0574Lo i).toQ : ℝ) ≤ ((L0574Cq i).toQ : ℝ) := by
  intro i
  have h : (L0574Lo i).toQ ≤ (L0574Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0574Hhi : ∀ i, ((L0574Cq i).toQ : ℝ) ≤ ((L0574Hi i).toQ : ℝ) := by
  intro i
  have h : (L0574Cq i).toQ ≤ (L0574Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0574Hwlo : ∀ i, ((L0574Cq i).toQ : ℝ) - ((L0574Lo i).toQ : ℝ) ≤ ((L0574Wq i).toQ : ℝ) := by
  intro i
  have h : (L0574Cq i).toQ - (L0574Lo i).toQ ≤ (L0574Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0574Hwhi : ∀ i, ((L0574Hi i).toQ : ℝ) - ((L0574Cq i).toQ : ℝ) ≤ ((L0574Wq i).toQ : ℝ) := by
  intro i
  have h : (L0574Hi i).toQ - (L0574Cq i).toQ ≤ (L0574Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0574Ctx : NLCtx L0574Cert :=
  mkCtx L0574Cert L0574Hlo L0574Hhi L0574Hwlo L0574Hwhi

/-- **The packed terminal accepts `L0574`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0574Term : pCheckTerm L0574W L0574Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0574TermPos : ∀ x ∈ L0574Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0574Ctx) L0574W_le L0574W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0574Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0574Shape pshapes_len)
    L0574Shape hpos hfoldPS L0574Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0574Bank {x : Fin 6 → ℝ} (hx : x ∈ L0574Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0574TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0575 -/

def L0575Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0575Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0575Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0575Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0575Cert : NLICert6 := mkRad2Cert L0575Lo L0575Hi L0575Cq L0575Wq

def L0575W : Fin 6 → PInt := rad2W L0575Cert

theorem L0575W_le : ∀ i, (L0575Cert.wq i).toQ ≤ (L0575W i).toQ := rad2W_le _

theorem L0575W_nonneg : ∀ i, 0 ≤ (L0575Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0575Wq i).toQ := by fin_cases i <;> norm_num [L0575Wq, QR.toQ]
  exact h

theorem L0575Shape : L0575Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0575Hlo : ∀ i, ((L0575Lo i).toQ : ℝ) ≤ ((L0575Cq i).toQ : ℝ) := by
  intro i
  have h : (L0575Lo i).toQ ≤ (L0575Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0575Hhi : ∀ i, ((L0575Cq i).toQ : ℝ) ≤ ((L0575Hi i).toQ : ℝ) := by
  intro i
  have h : (L0575Cq i).toQ ≤ (L0575Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0575Hwlo : ∀ i, ((L0575Cq i).toQ : ℝ) - ((L0575Lo i).toQ : ℝ) ≤ ((L0575Wq i).toQ : ℝ) := by
  intro i
  have h : (L0575Cq i).toQ - (L0575Lo i).toQ ≤ (L0575Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0575Hwhi : ∀ i, ((L0575Hi i).toQ : ℝ) - ((L0575Cq i).toQ : ℝ) ≤ ((L0575Wq i).toQ : ℝ) := by
  intro i
  have h : (L0575Hi i).toQ - (L0575Cq i).toQ ≤ (L0575Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0575Ctx : NLCtx L0575Cert :=
  mkCtx L0575Cert L0575Hlo L0575Hhi L0575Hwlo L0575Hwhi

/-- **The packed terminal accepts `L0575`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0575Term : pCheckTerm L0575W L0575Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0575TermPos : ∀ x ∈ L0575Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0575Ctx) L0575W_le L0575W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0575Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0575Shape pshapes_len)
    L0575Shape hpos hfoldPS L0575Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0575Bank {x : Fin 6 → ℝ} (hx : x ∈ L0575Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0575TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
