/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_160 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2560 -/

def L2560Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2560Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2560Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2560Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2560Cert : NLICert6 := mkRad2Cert L2560Lo L2560Hi L2560Cq L2560Wq

def L2560W : Fin 6 → PInt := rad2W L2560Cert

theorem L2560W_le : ∀ i, (L2560Cert.wq i).toQ ≤ (L2560W i).toQ := rad2W_le _

theorem L2560W_nonneg : ∀ i, 0 ≤ (L2560Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2560Wq i).toQ := by fin_cases i <;> norm_num [L2560Wq, QR.toQ]
  exact h

theorem L2560Shape : L2560Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2560Hlo : ∀ i, ((L2560Lo i).toQ : ℝ) ≤ ((L2560Cq i).toQ : ℝ) := by
  intro i
  have h : (L2560Lo i).toQ ≤ (L2560Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2560Hhi : ∀ i, ((L2560Cq i).toQ : ℝ) ≤ ((L2560Hi i).toQ : ℝ) := by
  intro i
  have h : (L2560Cq i).toQ ≤ (L2560Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2560Hwlo : ∀ i, ((L2560Cq i).toQ : ℝ) - ((L2560Lo i).toQ : ℝ) ≤ ((L2560Wq i).toQ : ℝ) := by
  intro i
  have h : (L2560Cq i).toQ - (L2560Lo i).toQ ≤ (L2560Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2560Hwhi : ∀ i, ((L2560Hi i).toQ : ℝ) - ((L2560Cq i).toQ : ℝ) ≤ ((L2560Wq i).toQ : ℝ) := by
  intro i
  have h : (L2560Hi i).toQ - (L2560Cq i).toQ ≤ (L2560Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2560Ctx : NLCtx L2560Cert :=
  mkCtx L2560Cert L2560Hlo L2560Hhi L2560Hwlo L2560Hwhi

/-- **The packed terminal accepts `L2560`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2560Term : pCheckTerm L2560W L2560Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2560TermPos : ∀ x ∈ L2560Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2560Ctx) L2560W_le L2560W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2560Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2560Shape pshapes_len)
    L2560Shape hpos hfoldPS L2560Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2560Bank {x : Fin 6 → ℝ} (hx : x ∈ L2560Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2560TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2561 -/

def L2561Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2561Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2561Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2561Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2561Cert : NLICert6 := mkRad2Cert L2561Lo L2561Hi L2561Cq L2561Wq

def L2561W : Fin 6 → PInt := rad2W L2561Cert

theorem L2561W_le : ∀ i, (L2561Cert.wq i).toQ ≤ (L2561W i).toQ := rad2W_le _

theorem L2561W_nonneg : ∀ i, 0 ≤ (L2561Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2561Wq i).toQ := by fin_cases i <;> norm_num [L2561Wq, QR.toQ]
  exact h

theorem L2561Shape : L2561Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2561Hlo : ∀ i, ((L2561Lo i).toQ : ℝ) ≤ ((L2561Cq i).toQ : ℝ) := by
  intro i
  have h : (L2561Lo i).toQ ≤ (L2561Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2561Hhi : ∀ i, ((L2561Cq i).toQ : ℝ) ≤ ((L2561Hi i).toQ : ℝ) := by
  intro i
  have h : (L2561Cq i).toQ ≤ (L2561Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2561Hwlo : ∀ i, ((L2561Cq i).toQ : ℝ) - ((L2561Lo i).toQ : ℝ) ≤ ((L2561Wq i).toQ : ℝ) := by
  intro i
  have h : (L2561Cq i).toQ - (L2561Lo i).toQ ≤ (L2561Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2561Hwhi : ∀ i, ((L2561Hi i).toQ : ℝ) - ((L2561Cq i).toQ : ℝ) ≤ ((L2561Wq i).toQ : ℝ) := by
  intro i
  have h : (L2561Hi i).toQ - (L2561Cq i).toQ ≤ (L2561Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2561Ctx : NLCtx L2561Cert :=
  mkCtx L2561Cert L2561Hlo L2561Hhi L2561Hwlo L2561Hwhi

/-- **The packed terminal accepts `L2561`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2561Term : pCheckTerm L2561W L2561Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2561TermPos : ∀ x ∈ L2561Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2561Ctx) L2561W_le L2561W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2561Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2561Shape pshapes_len)
    L2561Shape hpos hfoldPS L2561Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2561Bank {x : Fin 6 → ℝ} (hx : x ∈ L2561Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2561TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2562 -/

def L2562Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2562Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2562Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2562Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2562Cert : NLICert6 := mkRad2Cert L2562Lo L2562Hi L2562Cq L2562Wq

def L2562W : Fin 6 → PInt := rad2W L2562Cert

theorem L2562W_le : ∀ i, (L2562Cert.wq i).toQ ≤ (L2562W i).toQ := rad2W_le _

theorem L2562W_nonneg : ∀ i, 0 ≤ (L2562Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2562Wq i).toQ := by fin_cases i <;> norm_num [L2562Wq, QR.toQ]
  exact h

theorem L2562Shape : L2562Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2562Hlo : ∀ i, ((L2562Lo i).toQ : ℝ) ≤ ((L2562Cq i).toQ : ℝ) := by
  intro i
  have h : (L2562Lo i).toQ ≤ (L2562Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2562Hhi : ∀ i, ((L2562Cq i).toQ : ℝ) ≤ ((L2562Hi i).toQ : ℝ) := by
  intro i
  have h : (L2562Cq i).toQ ≤ (L2562Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2562Hwlo : ∀ i, ((L2562Cq i).toQ : ℝ) - ((L2562Lo i).toQ : ℝ) ≤ ((L2562Wq i).toQ : ℝ) := by
  intro i
  have h : (L2562Cq i).toQ - (L2562Lo i).toQ ≤ (L2562Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2562Hwhi : ∀ i, ((L2562Hi i).toQ : ℝ) - ((L2562Cq i).toQ : ℝ) ≤ ((L2562Wq i).toQ : ℝ) := by
  intro i
  have h : (L2562Hi i).toQ - (L2562Cq i).toQ ≤ (L2562Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2562Ctx : NLCtx L2562Cert :=
  mkCtx L2562Cert L2562Hlo L2562Hhi L2562Hwlo L2562Hwhi

/-- **The packed terminal accepts `L2562`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2562Term : pCheckTerm L2562W L2562Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2562TermPos : ∀ x ∈ L2562Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2562Ctx) L2562W_le L2562W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2562Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2562Shape pshapes_len)
    L2562Shape hpos hfoldPS L2562Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2562Bank {x : Fin 6 → ℝ} (hx : x ∈ L2562Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2562TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2563 -/

def L2563Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2563Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2563Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2563Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2563Cert : NLICert6 := mkRad2Cert L2563Lo L2563Hi L2563Cq L2563Wq

def L2563W : Fin 6 → PInt := rad2W L2563Cert

theorem L2563W_le : ∀ i, (L2563Cert.wq i).toQ ≤ (L2563W i).toQ := rad2W_le _

theorem L2563W_nonneg : ∀ i, 0 ≤ (L2563Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2563Wq i).toQ := by fin_cases i <;> norm_num [L2563Wq, QR.toQ]
  exact h

theorem L2563Shape : L2563Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2563Hlo : ∀ i, ((L2563Lo i).toQ : ℝ) ≤ ((L2563Cq i).toQ : ℝ) := by
  intro i
  have h : (L2563Lo i).toQ ≤ (L2563Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2563Hhi : ∀ i, ((L2563Cq i).toQ : ℝ) ≤ ((L2563Hi i).toQ : ℝ) := by
  intro i
  have h : (L2563Cq i).toQ ≤ (L2563Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2563Hwlo : ∀ i, ((L2563Cq i).toQ : ℝ) - ((L2563Lo i).toQ : ℝ) ≤ ((L2563Wq i).toQ : ℝ) := by
  intro i
  have h : (L2563Cq i).toQ - (L2563Lo i).toQ ≤ (L2563Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2563Hwhi : ∀ i, ((L2563Hi i).toQ : ℝ) - ((L2563Cq i).toQ : ℝ) ≤ ((L2563Wq i).toQ : ℝ) := by
  intro i
  have h : (L2563Hi i).toQ - (L2563Cq i).toQ ≤ (L2563Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2563Ctx : NLCtx L2563Cert :=
  mkCtx L2563Cert L2563Hlo L2563Hhi L2563Hwlo L2563Hwhi

/-- **The packed terminal accepts `L2563`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2563Term : pCheckTerm L2563W L2563Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2563TermPos : ∀ x ∈ L2563Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2563Ctx) L2563W_le L2563W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2563Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2563Shape pshapes_len)
    L2563Shape hpos hfoldPS L2563Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2563Bank {x : Fin 6 → ℝ} (hx : x ∈ L2563Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2563TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2564 -/

def L2564Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2564Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2564Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2564Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2564Cert : NLICert6 := mkRad2Cert L2564Lo L2564Hi L2564Cq L2564Wq

def L2564W : Fin 6 → PInt := rad2W L2564Cert

theorem L2564W_le : ∀ i, (L2564Cert.wq i).toQ ≤ (L2564W i).toQ := rad2W_le _

theorem L2564W_nonneg : ∀ i, 0 ≤ (L2564Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2564Wq i).toQ := by fin_cases i <;> norm_num [L2564Wq, QR.toQ]
  exact h

theorem L2564Shape : L2564Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2564Hlo : ∀ i, ((L2564Lo i).toQ : ℝ) ≤ ((L2564Cq i).toQ : ℝ) := by
  intro i
  have h : (L2564Lo i).toQ ≤ (L2564Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2564Hhi : ∀ i, ((L2564Cq i).toQ : ℝ) ≤ ((L2564Hi i).toQ : ℝ) := by
  intro i
  have h : (L2564Cq i).toQ ≤ (L2564Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2564Hwlo : ∀ i, ((L2564Cq i).toQ : ℝ) - ((L2564Lo i).toQ : ℝ) ≤ ((L2564Wq i).toQ : ℝ) := by
  intro i
  have h : (L2564Cq i).toQ - (L2564Lo i).toQ ≤ (L2564Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2564Hwhi : ∀ i, ((L2564Hi i).toQ : ℝ) - ((L2564Cq i).toQ : ℝ) ≤ ((L2564Wq i).toQ : ℝ) := by
  intro i
  have h : (L2564Hi i).toQ - (L2564Cq i).toQ ≤ (L2564Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2564Ctx : NLCtx L2564Cert :=
  mkCtx L2564Cert L2564Hlo L2564Hhi L2564Hwlo L2564Hwhi

/-- **The packed terminal accepts `L2564`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2564Term : pCheckTerm L2564W L2564Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2564TermPos : ∀ x ∈ L2564Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2564Ctx) L2564W_le L2564W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2564Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2564Shape pshapes_len)
    L2564Shape hpos hfoldPS L2564Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2564Bank {x : Fin 6 → ℝ} (hx : x ∈ L2564Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2564TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2565 -/

def L2565Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2565Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2565Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2565Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2565Cert : NLICert6 := mkRad2Cert L2565Lo L2565Hi L2565Cq L2565Wq

def L2565W : Fin 6 → PInt := rad2W L2565Cert

theorem L2565W_le : ∀ i, (L2565Cert.wq i).toQ ≤ (L2565W i).toQ := rad2W_le _

theorem L2565W_nonneg : ∀ i, 0 ≤ (L2565Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2565Wq i).toQ := by fin_cases i <;> norm_num [L2565Wq, QR.toQ]
  exact h

theorem L2565Shape : L2565Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2565Hlo : ∀ i, ((L2565Lo i).toQ : ℝ) ≤ ((L2565Cq i).toQ : ℝ) := by
  intro i
  have h : (L2565Lo i).toQ ≤ (L2565Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2565Hhi : ∀ i, ((L2565Cq i).toQ : ℝ) ≤ ((L2565Hi i).toQ : ℝ) := by
  intro i
  have h : (L2565Cq i).toQ ≤ (L2565Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2565Hwlo : ∀ i, ((L2565Cq i).toQ : ℝ) - ((L2565Lo i).toQ : ℝ) ≤ ((L2565Wq i).toQ : ℝ) := by
  intro i
  have h : (L2565Cq i).toQ - (L2565Lo i).toQ ≤ (L2565Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2565Hwhi : ∀ i, ((L2565Hi i).toQ : ℝ) - ((L2565Cq i).toQ : ℝ) ≤ ((L2565Wq i).toQ : ℝ) := by
  intro i
  have h : (L2565Hi i).toQ - (L2565Cq i).toQ ≤ (L2565Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2565Ctx : NLCtx L2565Cert :=
  mkCtx L2565Cert L2565Hlo L2565Hhi L2565Hwlo L2565Hwhi

/-- **The packed terminal accepts `L2565`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2565Term : pCheckTerm L2565W L2565Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2565TermPos : ∀ x ∈ L2565Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2565Ctx) L2565W_le L2565W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2565Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2565Shape pshapes_len)
    L2565Shape hpos hfoldPS L2565Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2565Bank {x : Fin 6 → ℝ} (hx : x ∈ L2565Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2565TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2566 -/

def L2566Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2566Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2566Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2566Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2566Cert : NLICert6 := mkRad2Cert L2566Lo L2566Hi L2566Cq L2566Wq

def L2566W : Fin 6 → PInt := rad2W L2566Cert

theorem L2566W_le : ∀ i, (L2566Cert.wq i).toQ ≤ (L2566W i).toQ := rad2W_le _

theorem L2566W_nonneg : ∀ i, 0 ≤ (L2566Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2566Wq i).toQ := by fin_cases i <;> norm_num [L2566Wq, QR.toQ]
  exact h

theorem L2566Shape : L2566Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2566Hlo : ∀ i, ((L2566Lo i).toQ : ℝ) ≤ ((L2566Cq i).toQ : ℝ) := by
  intro i
  have h : (L2566Lo i).toQ ≤ (L2566Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2566Hhi : ∀ i, ((L2566Cq i).toQ : ℝ) ≤ ((L2566Hi i).toQ : ℝ) := by
  intro i
  have h : (L2566Cq i).toQ ≤ (L2566Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2566Hwlo : ∀ i, ((L2566Cq i).toQ : ℝ) - ((L2566Lo i).toQ : ℝ) ≤ ((L2566Wq i).toQ : ℝ) := by
  intro i
  have h : (L2566Cq i).toQ - (L2566Lo i).toQ ≤ (L2566Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2566Hwhi : ∀ i, ((L2566Hi i).toQ : ℝ) - ((L2566Cq i).toQ : ℝ) ≤ ((L2566Wq i).toQ : ℝ) := by
  intro i
  have h : (L2566Hi i).toQ - (L2566Cq i).toQ ≤ (L2566Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2566Ctx : NLCtx L2566Cert :=
  mkCtx L2566Cert L2566Hlo L2566Hhi L2566Hwlo L2566Hwhi

/-- **The packed terminal accepts `L2566`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2566Term : pCheckTerm L2566W L2566Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2566TermPos : ∀ x ∈ L2566Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2566Ctx) L2566W_le L2566W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2566Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2566Shape pshapes_len)
    L2566Shape hpos hfoldPS L2566Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2566Bank {x : Fin 6 → ℝ} (hx : x ∈ L2566Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2566TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2567 -/

def L2567Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2567Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2567Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2567Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2567Cert : NLICert6 := mkRad2Cert L2567Lo L2567Hi L2567Cq L2567Wq

def L2567W : Fin 6 → PInt := rad2W L2567Cert

theorem L2567W_le : ∀ i, (L2567Cert.wq i).toQ ≤ (L2567W i).toQ := rad2W_le _

theorem L2567W_nonneg : ∀ i, 0 ≤ (L2567Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2567Wq i).toQ := by fin_cases i <;> norm_num [L2567Wq, QR.toQ]
  exact h

theorem L2567Shape : L2567Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2567Hlo : ∀ i, ((L2567Lo i).toQ : ℝ) ≤ ((L2567Cq i).toQ : ℝ) := by
  intro i
  have h : (L2567Lo i).toQ ≤ (L2567Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2567Hhi : ∀ i, ((L2567Cq i).toQ : ℝ) ≤ ((L2567Hi i).toQ : ℝ) := by
  intro i
  have h : (L2567Cq i).toQ ≤ (L2567Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2567Hwlo : ∀ i, ((L2567Cq i).toQ : ℝ) - ((L2567Lo i).toQ : ℝ) ≤ ((L2567Wq i).toQ : ℝ) := by
  intro i
  have h : (L2567Cq i).toQ - (L2567Lo i).toQ ≤ (L2567Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2567Hwhi : ∀ i, ((L2567Hi i).toQ : ℝ) - ((L2567Cq i).toQ : ℝ) ≤ ((L2567Wq i).toQ : ℝ) := by
  intro i
  have h : (L2567Hi i).toQ - (L2567Cq i).toQ ≤ (L2567Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2567Ctx : NLCtx L2567Cert :=
  mkCtx L2567Cert L2567Hlo L2567Hhi L2567Hwlo L2567Hwhi

/-- **The packed terminal accepts `L2567`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2567Term : pCheckTerm L2567W L2567Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2567TermPos : ∀ x ∈ L2567Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2567Ctx) L2567W_le L2567W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2567Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2567Shape pshapes_len)
    L2567Shape hpos hfoldPS L2567Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2567Bank {x : Fin 6 → ℝ} (hx : x ∈ L2567Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2567TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2568 -/

def L2568Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2568Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2568Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2568Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2568Cert : NLICert6 := mkRad2Cert L2568Lo L2568Hi L2568Cq L2568Wq

def L2568W : Fin 6 → PInt := rad2W L2568Cert

theorem L2568W_le : ∀ i, (L2568Cert.wq i).toQ ≤ (L2568W i).toQ := rad2W_le _

theorem L2568W_nonneg : ∀ i, 0 ≤ (L2568Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2568Wq i).toQ := by fin_cases i <;> norm_num [L2568Wq, QR.toQ]
  exact h

theorem L2568Shape : L2568Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2568Hlo : ∀ i, ((L2568Lo i).toQ : ℝ) ≤ ((L2568Cq i).toQ : ℝ) := by
  intro i
  have h : (L2568Lo i).toQ ≤ (L2568Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2568Hhi : ∀ i, ((L2568Cq i).toQ : ℝ) ≤ ((L2568Hi i).toQ : ℝ) := by
  intro i
  have h : (L2568Cq i).toQ ≤ (L2568Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2568Hwlo : ∀ i, ((L2568Cq i).toQ : ℝ) - ((L2568Lo i).toQ : ℝ) ≤ ((L2568Wq i).toQ : ℝ) := by
  intro i
  have h : (L2568Cq i).toQ - (L2568Lo i).toQ ≤ (L2568Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2568Hwhi : ∀ i, ((L2568Hi i).toQ : ℝ) - ((L2568Cq i).toQ : ℝ) ≤ ((L2568Wq i).toQ : ℝ) := by
  intro i
  have h : (L2568Hi i).toQ - (L2568Cq i).toQ ≤ (L2568Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2568Ctx : NLCtx L2568Cert :=
  mkCtx L2568Cert L2568Hlo L2568Hhi L2568Hwlo L2568Hwhi

/-- **The packed terminal accepts `L2568`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2568Term : pCheckTerm L2568W L2568Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2568TermPos : ∀ x ∈ L2568Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2568Ctx) L2568W_le L2568W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2568Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2568Shape pshapes_len)
    L2568Shape hpos hfoldPS L2568Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2568Bank {x : Fin 6 → ℝ} (hx : x ∈ L2568Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2568TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2569 -/

def L2569Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2569Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2569Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2569Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2569Cert : NLICert6 := mkRad2Cert L2569Lo L2569Hi L2569Cq L2569Wq

def L2569W : Fin 6 → PInt := rad2W L2569Cert

theorem L2569W_le : ∀ i, (L2569Cert.wq i).toQ ≤ (L2569W i).toQ := rad2W_le _

theorem L2569W_nonneg : ∀ i, 0 ≤ (L2569Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2569Wq i).toQ := by fin_cases i <;> norm_num [L2569Wq, QR.toQ]
  exact h

theorem L2569Shape : L2569Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2569Hlo : ∀ i, ((L2569Lo i).toQ : ℝ) ≤ ((L2569Cq i).toQ : ℝ) := by
  intro i
  have h : (L2569Lo i).toQ ≤ (L2569Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2569Hhi : ∀ i, ((L2569Cq i).toQ : ℝ) ≤ ((L2569Hi i).toQ : ℝ) := by
  intro i
  have h : (L2569Cq i).toQ ≤ (L2569Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2569Hwlo : ∀ i, ((L2569Cq i).toQ : ℝ) - ((L2569Lo i).toQ : ℝ) ≤ ((L2569Wq i).toQ : ℝ) := by
  intro i
  have h : (L2569Cq i).toQ - (L2569Lo i).toQ ≤ (L2569Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2569Hwhi : ∀ i, ((L2569Hi i).toQ : ℝ) - ((L2569Cq i).toQ : ℝ) ≤ ((L2569Wq i).toQ : ℝ) := by
  intro i
  have h : (L2569Hi i).toQ - (L2569Cq i).toQ ≤ (L2569Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2569Ctx : NLCtx L2569Cert :=
  mkCtx L2569Cert L2569Hlo L2569Hhi L2569Hwlo L2569Hwhi

/-- **The packed terminal accepts `L2569`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2569Term : pCheckTerm L2569W L2569Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2569TermPos : ∀ x ∈ L2569Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2569Ctx) L2569W_le L2569W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2569Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2569Shape pshapes_len)
    L2569Shape hpos hfoldPS L2569Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2569Bank {x : Fin 6 → ℝ} (hx : x ∈ L2569Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2569TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2570 -/

def L2570Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2570Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2570Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2570Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2570Cert : NLICert6 := mkRad2Cert L2570Lo L2570Hi L2570Cq L2570Wq

def L2570W : Fin 6 → PInt := rad2W L2570Cert

theorem L2570W_le : ∀ i, (L2570Cert.wq i).toQ ≤ (L2570W i).toQ := rad2W_le _

theorem L2570W_nonneg : ∀ i, 0 ≤ (L2570Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2570Wq i).toQ := by fin_cases i <;> norm_num [L2570Wq, QR.toQ]
  exact h

theorem L2570Shape : L2570Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2570Hlo : ∀ i, ((L2570Lo i).toQ : ℝ) ≤ ((L2570Cq i).toQ : ℝ) := by
  intro i
  have h : (L2570Lo i).toQ ≤ (L2570Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2570Hhi : ∀ i, ((L2570Cq i).toQ : ℝ) ≤ ((L2570Hi i).toQ : ℝ) := by
  intro i
  have h : (L2570Cq i).toQ ≤ (L2570Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2570Hwlo : ∀ i, ((L2570Cq i).toQ : ℝ) - ((L2570Lo i).toQ : ℝ) ≤ ((L2570Wq i).toQ : ℝ) := by
  intro i
  have h : (L2570Cq i).toQ - (L2570Lo i).toQ ≤ (L2570Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2570Hwhi : ∀ i, ((L2570Hi i).toQ : ℝ) - ((L2570Cq i).toQ : ℝ) ≤ ((L2570Wq i).toQ : ℝ) := by
  intro i
  have h : (L2570Hi i).toQ - (L2570Cq i).toQ ≤ (L2570Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2570Ctx : NLCtx L2570Cert :=
  mkCtx L2570Cert L2570Hlo L2570Hhi L2570Hwlo L2570Hwhi

/-- **The packed terminal accepts `L2570`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2570Term : pCheckTerm L2570W L2570Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2570TermPos : ∀ x ∈ L2570Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2570Ctx) L2570W_le L2570W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2570Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2570Shape pshapes_len)
    L2570Shape hpos hfoldPS L2570Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2570Bank {x : Fin 6 → ℝ} (hx : x ∈ L2570Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2570TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2571 -/

def L2571Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2571Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2571Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2571Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2571Cert : NLICert6 := mkRad2Cert L2571Lo L2571Hi L2571Cq L2571Wq

def L2571W : Fin 6 → PInt := rad2W L2571Cert

theorem L2571W_le : ∀ i, (L2571Cert.wq i).toQ ≤ (L2571W i).toQ := rad2W_le _

theorem L2571W_nonneg : ∀ i, 0 ≤ (L2571Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2571Wq i).toQ := by fin_cases i <;> norm_num [L2571Wq, QR.toQ]
  exact h

theorem L2571Shape : L2571Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2571Hlo : ∀ i, ((L2571Lo i).toQ : ℝ) ≤ ((L2571Cq i).toQ : ℝ) := by
  intro i
  have h : (L2571Lo i).toQ ≤ (L2571Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2571Hhi : ∀ i, ((L2571Cq i).toQ : ℝ) ≤ ((L2571Hi i).toQ : ℝ) := by
  intro i
  have h : (L2571Cq i).toQ ≤ (L2571Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2571Hwlo : ∀ i, ((L2571Cq i).toQ : ℝ) - ((L2571Lo i).toQ : ℝ) ≤ ((L2571Wq i).toQ : ℝ) := by
  intro i
  have h : (L2571Cq i).toQ - (L2571Lo i).toQ ≤ (L2571Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2571Hwhi : ∀ i, ((L2571Hi i).toQ : ℝ) - ((L2571Cq i).toQ : ℝ) ≤ ((L2571Wq i).toQ : ℝ) := by
  intro i
  have h : (L2571Hi i).toQ - (L2571Cq i).toQ ≤ (L2571Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2571Ctx : NLCtx L2571Cert :=
  mkCtx L2571Cert L2571Hlo L2571Hhi L2571Hwlo L2571Hwhi

/-- **The packed terminal accepts `L2571`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2571Term : pCheckTerm L2571W L2571Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2571TermPos : ∀ x ∈ L2571Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2571Ctx) L2571W_le L2571W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2571Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2571Shape pshapes_len)
    L2571Shape hpos hfoldPS L2571Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2571Bank {x : Fin 6 → ℝ} (hx : x ∈ L2571Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2571TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2572 -/

def L2572Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2572Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2572Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2572Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2572Cert : NLICert6 := mkRad2Cert L2572Lo L2572Hi L2572Cq L2572Wq

def L2572W : Fin 6 → PInt := rad2W L2572Cert

theorem L2572W_le : ∀ i, (L2572Cert.wq i).toQ ≤ (L2572W i).toQ := rad2W_le _

theorem L2572W_nonneg : ∀ i, 0 ≤ (L2572Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2572Wq i).toQ := by fin_cases i <;> norm_num [L2572Wq, QR.toQ]
  exact h

theorem L2572Shape : L2572Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2572Hlo : ∀ i, ((L2572Lo i).toQ : ℝ) ≤ ((L2572Cq i).toQ : ℝ) := by
  intro i
  have h : (L2572Lo i).toQ ≤ (L2572Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2572Hhi : ∀ i, ((L2572Cq i).toQ : ℝ) ≤ ((L2572Hi i).toQ : ℝ) := by
  intro i
  have h : (L2572Cq i).toQ ≤ (L2572Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2572Hwlo : ∀ i, ((L2572Cq i).toQ : ℝ) - ((L2572Lo i).toQ : ℝ) ≤ ((L2572Wq i).toQ : ℝ) := by
  intro i
  have h : (L2572Cq i).toQ - (L2572Lo i).toQ ≤ (L2572Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2572Hwhi : ∀ i, ((L2572Hi i).toQ : ℝ) - ((L2572Cq i).toQ : ℝ) ≤ ((L2572Wq i).toQ : ℝ) := by
  intro i
  have h : (L2572Hi i).toQ - (L2572Cq i).toQ ≤ (L2572Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2572Ctx : NLCtx L2572Cert :=
  mkCtx L2572Cert L2572Hlo L2572Hhi L2572Hwlo L2572Hwhi

/-- **The packed terminal accepts `L2572`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2572Term : pCheckTerm L2572W L2572Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2572TermPos : ∀ x ∈ L2572Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2572Ctx) L2572W_le L2572W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2572Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2572Shape pshapes_len)
    L2572Shape hpos hfoldPS L2572Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2572Bank {x : Fin 6 → ℝ} (hx : x ∈ L2572Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2572TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2573 -/

def L2573Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2573Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2573Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2573Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2573Cert : NLICert6 := mkRad2Cert L2573Lo L2573Hi L2573Cq L2573Wq

def L2573W : Fin 6 → PInt := rad2W L2573Cert

theorem L2573W_le : ∀ i, (L2573Cert.wq i).toQ ≤ (L2573W i).toQ := rad2W_le _

theorem L2573W_nonneg : ∀ i, 0 ≤ (L2573Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2573Wq i).toQ := by fin_cases i <;> norm_num [L2573Wq, QR.toQ]
  exact h

theorem L2573Shape : L2573Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2573Hlo : ∀ i, ((L2573Lo i).toQ : ℝ) ≤ ((L2573Cq i).toQ : ℝ) := by
  intro i
  have h : (L2573Lo i).toQ ≤ (L2573Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2573Hhi : ∀ i, ((L2573Cq i).toQ : ℝ) ≤ ((L2573Hi i).toQ : ℝ) := by
  intro i
  have h : (L2573Cq i).toQ ≤ (L2573Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2573Hwlo : ∀ i, ((L2573Cq i).toQ : ℝ) - ((L2573Lo i).toQ : ℝ) ≤ ((L2573Wq i).toQ : ℝ) := by
  intro i
  have h : (L2573Cq i).toQ - (L2573Lo i).toQ ≤ (L2573Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2573Hwhi : ∀ i, ((L2573Hi i).toQ : ℝ) - ((L2573Cq i).toQ : ℝ) ≤ ((L2573Wq i).toQ : ℝ) := by
  intro i
  have h : (L2573Hi i).toQ - (L2573Cq i).toQ ≤ (L2573Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2573Ctx : NLCtx L2573Cert :=
  mkCtx L2573Cert L2573Hlo L2573Hhi L2573Hwlo L2573Hwhi

/-- **The packed terminal accepts `L2573`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2573Term : pCheckTerm L2573W L2573Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2573TermPos : ∀ x ∈ L2573Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2573Ctx) L2573W_le L2573W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2573Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2573Shape pshapes_len)
    L2573Shape hpos hfoldPS L2573Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2573Bank {x : Fin 6 → ℝ} (hx : x ∈ L2573Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2573TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2574 -/

def L2574Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2574Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2574Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2574Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2574Cert : NLICert6 := mkRad2Cert L2574Lo L2574Hi L2574Cq L2574Wq

def L2574W : Fin 6 → PInt := rad2W L2574Cert

theorem L2574W_le : ∀ i, (L2574Cert.wq i).toQ ≤ (L2574W i).toQ := rad2W_le _

theorem L2574W_nonneg : ∀ i, 0 ≤ (L2574Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2574Wq i).toQ := by fin_cases i <;> norm_num [L2574Wq, QR.toQ]
  exact h

theorem L2574Shape : L2574Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2574Hlo : ∀ i, ((L2574Lo i).toQ : ℝ) ≤ ((L2574Cq i).toQ : ℝ) := by
  intro i
  have h : (L2574Lo i).toQ ≤ (L2574Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2574Hhi : ∀ i, ((L2574Cq i).toQ : ℝ) ≤ ((L2574Hi i).toQ : ℝ) := by
  intro i
  have h : (L2574Cq i).toQ ≤ (L2574Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2574Hwlo : ∀ i, ((L2574Cq i).toQ : ℝ) - ((L2574Lo i).toQ : ℝ) ≤ ((L2574Wq i).toQ : ℝ) := by
  intro i
  have h : (L2574Cq i).toQ - (L2574Lo i).toQ ≤ (L2574Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2574Hwhi : ∀ i, ((L2574Hi i).toQ : ℝ) - ((L2574Cq i).toQ : ℝ) ≤ ((L2574Wq i).toQ : ℝ) := by
  intro i
  have h : (L2574Hi i).toQ - (L2574Cq i).toQ ≤ (L2574Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2574Ctx : NLCtx L2574Cert :=
  mkCtx L2574Cert L2574Hlo L2574Hhi L2574Hwlo L2574Hwhi

/-- **The packed terminal accepts `L2574`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2574Term : pCheckTerm L2574W L2574Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2574TermPos : ∀ x ∈ L2574Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2574Ctx) L2574W_le L2574W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2574Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2574Shape pshapes_len)
    L2574Shape hpos hfoldPS L2574Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2574Bank {x : Fin 6 → ℝ} (hx : x ∈ L2574Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2574TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2575 -/

def L2575Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2575Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2575Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2575Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2575Cert : NLICert6 := mkRad2Cert L2575Lo L2575Hi L2575Cq L2575Wq

def L2575W : Fin 6 → PInt := rad2W L2575Cert

theorem L2575W_le : ∀ i, (L2575Cert.wq i).toQ ≤ (L2575W i).toQ := rad2W_le _

theorem L2575W_nonneg : ∀ i, 0 ≤ (L2575Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2575Wq i).toQ := by fin_cases i <;> norm_num [L2575Wq, QR.toQ]
  exact h

theorem L2575Shape : L2575Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2575Hlo : ∀ i, ((L2575Lo i).toQ : ℝ) ≤ ((L2575Cq i).toQ : ℝ) := by
  intro i
  have h : (L2575Lo i).toQ ≤ (L2575Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2575Hhi : ∀ i, ((L2575Cq i).toQ : ℝ) ≤ ((L2575Hi i).toQ : ℝ) := by
  intro i
  have h : (L2575Cq i).toQ ≤ (L2575Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2575Hwlo : ∀ i, ((L2575Cq i).toQ : ℝ) - ((L2575Lo i).toQ : ℝ) ≤ ((L2575Wq i).toQ : ℝ) := by
  intro i
  have h : (L2575Cq i).toQ - (L2575Lo i).toQ ≤ (L2575Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2575Hwhi : ∀ i, ((L2575Hi i).toQ : ℝ) - ((L2575Cq i).toQ : ℝ) ≤ ((L2575Wq i).toQ : ℝ) := by
  intro i
  have h : (L2575Hi i).toQ - (L2575Cq i).toQ ≤ (L2575Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2575Ctx : NLCtx L2575Cert :=
  mkCtx L2575Cert L2575Hlo L2575Hhi L2575Hwlo L2575Hwhi

/-- **The packed terminal accepts `L2575`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2575Term : pCheckTerm L2575W L2575Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2575TermPos : ∀ x ∈ L2575Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2575Ctx) L2575W_le L2575W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2575Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2575Shape pshapes_len)
    L2575Shape hpos hfoldPS L2575Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2575Bank {x : Fin 6 → ℝ} (hx : x ∈ L2575Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2575TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
