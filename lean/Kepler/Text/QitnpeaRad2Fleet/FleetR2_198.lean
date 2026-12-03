/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_198 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3168 -/

def L3168Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3168Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L3168Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3168Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3168Cert : NLICert6 := mkRad2Cert L3168Lo L3168Hi L3168Cq L3168Wq

def L3168W : Fin 6 → PInt := rad2W L3168Cert

theorem L3168W_le : ∀ i, (L3168Cert.wq i).toQ ≤ (L3168W i).toQ := rad2W_le _

theorem L3168W_nonneg : ∀ i, 0 ≤ (L3168Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3168Wq i).toQ := by fin_cases i <;> norm_num [L3168Wq, QR.toQ]
  exact h

theorem L3168Shape : L3168Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3168Hlo : ∀ i, ((L3168Lo i).toQ : ℝ) ≤ ((L3168Cq i).toQ : ℝ) := by
  intro i
  have h : (L3168Lo i).toQ ≤ (L3168Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3168Hhi : ∀ i, ((L3168Cq i).toQ : ℝ) ≤ ((L3168Hi i).toQ : ℝ) := by
  intro i
  have h : (L3168Cq i).toQ ≤ (L3168Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3168Hwlo : ∀ i, ((L3168Cq i).toQ : ℝ) - ((L3168Lo i).toQ : ℝ) ≤ ((L3168Wq i).toQ : ℝ) := by
  intro i
  have h : (L3168Cq i).toQ - (L3168Lo i).toQ ≤ (L3168Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3168Hwhi : ∀ i, ((L3168Hi i).toQ : ℝ) - ((L3168Cq i).toQ : ℝ) ≤ ((L3168Wq i).toQ : ℝ) := by
  intro i
  have h : (L3168Hi i).toQ - (L3168Cq i).toQ ≤ (L3168Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3168Ctx : NLCtx L3168Cert :=
  mkCtx L3168Cert L3168Hlo L3168Hhi L3168Hwlo L3168Hwhi

/-- **The packed terminal accepts `L3168`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3168Term : pCheckTerm L3168W L3168Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3168TermPos : ∀ x ∈ L3168Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3168Ctx) L3168W_le L3168W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3168Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3168Shape pshapes_len)
    L3168Shape hpos hfoldPS L3168Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3168Bank {x : Fin 6 → ℝ} (hx : x ∈ L3168Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3168TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3169 -/

def L3169Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3169Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3169Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L3169Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3169Cert : NLICert6 := mkRad2Cert L3169Lo L3169Hi L3169Cq L3169Wq

def L3169W : Fin 6 → PInt := rad2W L3169Cert

theorem L3169W_le : ∀ i, (L3169Cert.wq i).toQ ≤ (L3169W i).toQ := rad2W_le _

theorem L3169W_nonneg : ∀ i, 0 ≤ (L3169Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3169Wq i).toQ := by fin_cases i <;> norm_num [L3169Wq, QR.toQ]
  exact h

theorem L3169Shape : L3169Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3169Hlo : ∀ i, ((L3169Lo i).toQ : ℝ) ≤ ((L3169Cq i).toQ : ℝ) := by
  intro i
  have h : (L3169Lo i).toQ ≤ (L3169Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3169Hhi : ∀ i, ((L3169Cq i).toQ : ℝ) ≤ ((L3169Hi i).toQ : ℝ) := by
  intro i
  have h : (L3169Cq i).toQ ≤ (L3169Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3169Hwlo : ∀ i, ((L3169Cq i).toQ : ℝ) - ((L3169Lo i).toQ : ℝ) ≤ ((L3169Wq i).toQ : ℝ) := by
  intro i
  have h : (L3169Cq i).toQ - (L3169Lo i).toQ ≤ (L3169Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3169Hwhi : ∀ i, ((L3169Hi i).toQ : ℝ) - ((L3169Cq i).toQ : ℝ) ≤ ((L3169Wq i).toQ : ℝ) := by
  intro i
  have h : (L3169Hi i).toQ - (L3169Cq i).toQ ≤ (L3169Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3169Ctx : NLCtx L3169Cert :=
  mkCtx L3169Cert L3169Hlo L3169Hhi L3169Hwlo L3169Hwhi

/-- **The packed terminal accepts `L3169`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3169Term : pCheckTerm L3169W L3169Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3169TermPos : ∀ x ∈ L3169Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3169Ctx) L3169W_le L3169W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3169Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3169Shape pshapes_len)
    L3169Shape hpos hfoldPS L3169Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3169Bank {x : Fin 6 → ℝ} (hx : x ∈ L3169Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3169TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3170 -/

def L3170Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3170Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3170Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3170Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3170Cert : NLICert6 := mkRad2Cert L3170Lo L3170Hi L3170Cq L3170Wq

def L3170W : Fin 6 → PInt := rad2W L3170Cert

theorem L3170W_le : ∀ i, (L3170Cert.wq i).toQ ≤ (L3170W i).toQ := rad2W_le _

theorem L3170W_nonneg : ∀ i, 0 ≤ (L3170Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3170Wq i).toQ := by fin_cases i <;> norm_num [L3170Wq, QR.toQ]
  exact h

theorem L3170Shape : L3170Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3170Hlo : ∀ i, ((L3170Lo i).toQ : ℝ) ≤ ((L3170Cq i).toQ : ℝ) := by
  intro i
  have h : (L3170Lo i).toQ ≤ (L3170Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3170Hhi : ∀ i, ((L3170Cq i).toQ : ℝ) ≤ ((L3170Hi i).toQ : ℝ) := by
  intro i
  have h : (L3170Cq i).toQ ≤ (L3170Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3170Hwlo : ∀ i, ((L3170Cq i).toQ : ℝ) - ((L3170Lo i).toQ : ℝ) ≤ ((L3170Wq i).toQ : ℝ) := by
  intro i
  have h : (L3170Cq i).toQ - (L3170Lo i).toQ ≤ (L3170Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3170Hwhi : ∀ i, ((L3170Hi i).toQ : ℝ) - ((L3170Cq i).toQ : ℝ) ≤ ((L3170Wq i).toQ : ℝ) := by
  intro i
  have h : (L3170Hi i).toQ - (L3170Cq i).toQ ≤ (L3170Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3170Ctx : NLCtx L3170Cert :=
  mkCtx L3170Cert L3170Hlo L3170Hhi L3170Hwlo L3170Hwhi

/-- **The packed terminal accepts `L3170`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3170Term : pCheckTerm L3170W L3170Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3170TermPos : ∀ x ∈ L3170Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3170Ctx) L3170W_le L3170W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3170Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3170Shape pshapes_len)
    L3170Shape hpos hfoldPS L3170Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3170Bank {x : Fin 6 → ℝ} (hx : x ∈ L3170Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3170TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3171 -/

def L3171Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3171Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3171Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3171Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3171Cert : NLICert6 := mkRad2Cert L3171Lo L3171Hi L3171Cq L3171Wq

def L3171W : Fin 6 → PInt := rad2W L3171Cert

theorem L3171W_le : ∀ i, (L3171Cert.wq i).toQ ≤ (L3171W i).toQ := rad2W_le _

theorem L3171W_nonneg : ∀ i, 0 ≤ (L3171Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3171Wq i).toQ := by fin_cases i <;> norm_num [L3171Wq, QR.toQ]
  exact h

theorem L3171Shape : L3171Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3171Hlo : ∀ i, ((L3171Lo i).toQ : ℝ) ≤ ((L3171Cq i).toQ : ℝ) := by
  intro i
  have h : (L3171Lo i).toQ ≤ (L3171Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3171Hhi : ∀ i, ((L3171Cq i).toQ : ℝ) ≤ ((L3171Hi i).toQ : ℝ) := by
  intro i
  have h : (L3171Cq i).toQ ≤ (L3171Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3171Hwlo : ∀ i, ((L3171Cq i).toQ : ℝ) - ((L3171Lo i).toQ : ℝ) ≤ ((L3171Wq i).toQ : ℝ) := by
  intro i
  have h : (L3171Cq i).toQ - (L3171Lo i).toQ ≤ (L3171Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3171Hwhi : ∀ i, ((L3171Hi i).toQ : ℝ) - ((L3171Cq i).toQ : ℝ) ≤ ((L3171Wq i).toQ : ℝ) := by
  intro i
  have h : (L3171Hi i).toQ - (L3171Cq i).toQ ≤ (L3171Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3171Ctx : NLCtx L3171Cert :=
  mkCtx L3171Cert L3171Hlo L3171Hhi L3171Hwlo L3171Hwhi

/-- **The packed terminal accepts `L3171`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3171Term : pCheckTerm L3171W L3171Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3171TermPos : ∀ x ∈ L3171Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3171Ctx) L3171W_le L3171W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3171Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3171Shape pshapes_len)
    L3171Shape hpos hfoldPS L3171Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3171Bank {x : Fin 6 → ℝ} (hx : x ∈ L3171Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3171TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3172 -/

def L3172Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3172Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3172Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3172Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3172Cert : NLICert6 := mkRad2Cert L3172Lo L3172Hi L3172Cq L3172Wq

def L3172W : Fin 6 → PInt := rad2W L3172Cert

theorem L3172W_le : ∀ i, (L3172Cert.wq i).toQ ≤ (L3172W i).toQ := rad2W_le _

theorem L3172W_nonneg : ∀ i, 0 ≤ (L3172Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3172Wq i).toQ := by fin_cases i <;> norm_num [L3172Wq, QR.toQ]
  exact h

theorem L3172Shape : L3172Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3172Hlo : ∀ i, ((L3172Lo i).toQ : ℝ) ≤ ((L3172Cq i).toQ : ℝ) := by
  intro i
  have h : (L3172Lo i).toQ ≤ (L3172Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3172Hhi : ∀ i, ((L3172Cq i).toQ : ℝ) ≤ ((L3172Hi i).toQ : ℝ) := by
  intro i
  have h : (L3172Cq i).toQ ≤ (L3172Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3172Hwlo : ∀ i, ((L3172Cq i).toQ : ℝ) - ((L3172Lo i).toQ : ℝ) ≤ ((L3172Wq i).toQ : ℝ) := by
  intro i
  have h : (L3172Cq i).toQ - (L3172Lo i).toQ ≤ (L3172Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3172Hwhi : ∀ i, ((L3172Hi i).toQ : ℝ) - ((L3172Cq i).toQ : ℝ) ≤ ((L3172Wq i).toQ : ℝ) := by
  intro i
  have h : (L3172Hi i).toQ - (L3172Cq i).toQ ≤ (L3172Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3172Ctx : NLCtx L3172Cert :=
  mkCtx L3172Cert L3172Hlo L3172Hhi L3172Hwlo L3172Hwhi

/-- **The packed terminal accepts `L3172`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3172Term : pCheckTerm L3172W L3172Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3172TermPos : ∀ x ∈ L3172Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3172Ctx) L3172W_le L3172W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3172Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3172Shape pshapes_len)
    L3172Shape hpos hfoldPS L3172Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3172Bank {x : Fin 6 → ℝ} (hx : x ∈ L3172Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3172TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3173 -/

def L3173Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3173Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3173Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3173Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3173Cert : NLICert6 := mkRad2Cert L3173Lo L3173Hi L3173Cq L3173Wq

def L3173W : Fin 6 → PInt := rad2W L3173Cert

theorem L3173W_le : ∀ i, (L3173Cert.wq i).toQ ≤ (L3173W i).toQ := rad2W_le _

theorem L3173W_nonneg : ∀ i, 0 ≤ (L3173Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3173Wq i).toQ := by fin_cases i <;> norm_num [L3173Wq, QR.toQ]
  exact h

theorem L3173Shape : L3173Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3173Hlo : ∀ i, ((L3173Lo i).toQ : ℝ) ≤ ((L3173Cq i).toQ : ℝ) := by
  intro i
  have h : (L3173Lo i).toQ ≤ (L3173Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3173Hhi : ∀ i, ((L3173Cq i).toQ : ℝ) ≤ ((L3173Hi i).toQ : ℝ) := by
  intro i
  have h : (L3173Cq i).toQ ≤ (L3173Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3173Hwlo : ∀ i, ((L3173Cq i).toQ : ℝ) - ((L3173Lo i).toQ : ℝ) ≤ ((L3173Wq i).toQ : ℝ) := by
  intro i
  have h : (L3173Cq i).toQ - (L3173Lo i).toQ ≤ (L3173Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3173Hwhi : ∀ i, ((L3173Hi i).toQ : ℝ) - ((L3173Cq i).toQ : ℝ) ≤ ((L3173Wq i).toQ : ℝ) := by
  intro i
  have h : (L3173Hi i).toQ - (L3173Cq i).toQ ≤ (L3173Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3173Ctx : NLCtx L3173Cert :=
  mkCtx L3173Cert L3173Hlo L3173Hhi L3173Hwlo L3173Hwhi

/-- **The packed terminal accepts `L3173`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3173Term : pCheckTerm L3173W L3173Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3173TermPos : ∀ x ∈ L3173Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3173Ctx) L3173W_le L3173W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3173Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3173Shape pshapes_len)
    L3173Shape hpos hfoldPS L3173Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3173Bank {x : Fin 6 → ℝ} (hx : x ∈ L3173Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3173TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3174 -/

def L3174Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3174Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3174Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3174Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3174Cert : NLICert6 := mkRad2Cert L3174Lo L3174Hi L3174Cq L3174Wq

def L3174W : Fin 6 → PInt := rad2W L3174Cert

theorem L3174W_le : ∀ i, (L3174Cert.wq i).toQ ≤ (L3174W i).toQ := rad2W_le _

theorem L3174W_nonneg : ∀ i, 0 ≤ (L3174Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3174Wq i).toQ := by fin_cases i <;> norm_num [L3174Wq, QR.toQ]
  exact h

theorem L3174Shape : L3174Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3174Hlo : ∀ i, ((L3174Lo i).toQ : ℝ) ≤ ((L3174Cq i).toQ : ℝ) := by
  intro i
  have h : (L3174Lo i).toQ ≤ (L3174Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3174Hhi : ∀ i, ((L3174Cq i).toQ : ℝ) ≤ ((L3174Hi i).toQ : ℝ) := by
  intro i
  have h : (L3174Cq i).toQ ≤ (L3174Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3174Hwlo : ∀ i, ((L3174Cq i).toQ : ℝ) - ((L3174Lo i).toQ : ℝ) ≤ ((L3174Wq i).toQ : ℝ) := by
  intro i
  have h : (L3174Cq i).toQ - (L3174Lo i).toQ ≤ (L3174Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3174Hwhi : ∀ i, ((L3174Hi i).toQ : ℝ) - ((L3174Cq i).toQ : ℝ) ≤ ((L3174Wq i).toQ : ℝ) := by
  intro i
  have h : (L3174Hi i).toQ - (L3174Cq i).toQ ≤ (L3174Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3174Ctx : NLCtx L3174Cert :=
  mkCtx L3174Cert L3174Hlo L3174Hhi L3174Hwlo L3174Hwhi

/-- **The packed terminal accepts `L3174`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3174Term : pCheckTerm L3174W L3174Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3174TermPos : ∀ x ∈ L3174Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3174Ctx) L3174W_le L3174W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3174Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3174Shape pshapes_len)
    L3174Shape hpos hfoldPS L3174Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3174Bank {x : Fin 6 → ℝ} (hx : x ∈ L3174Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3174TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3175 -/

def L3175Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3175Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3175Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3175Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3175Cert : NLICert6 := mkRad2Cert L3175Lo L3175Hi L3175Cq L3175Wq

def L3175W : Fin 6 → PInt := rad2W L3175Cert

theorem L3175W_le : ∀ i, (L3175Cert.wq i).toQ ≤ (L3175W i).toQ := rad2W_le _

theorem L3175W_nonneg : ∀ i, 0 ≤ (L3175Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3175Wq i).toQ := by fin_cases i <;> norm_num [L3175Wq, QR.toQ]
  exact h

theorem L3175Shape : L3175Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3175Hlo : ∀ i, ((L3175Lo i).toQ : ℝ) ≤ ((L3175Cq i).toQ : ℝ) := by
  intro i
  have h : (L3175Lo i).toQ ≤ (L3175Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3175Hhi : ∀ i, ((L3175Cq i).toQ : ℝ) ≤ ((L3175Hi i).toQ : ℝ) := by
  intro i
  have h : (L3175Cq i).toQ ≤ (L3175Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3175Hwlo : ∀ i, ((L3175Cq i).toQ : ℝ) - ((L3175Lo i).toQ : ℝ) ≤ ((L3175Wq i).toQ : ℝ) := by
  intro i
  have h : (L3175Cq i).toQ - (L3175Lo i).toQ ≤ (L3175Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3175Hwhi : ∀ i, ((L3175Hi i).toQ : ℝ) - ((L3175Cq i).toQ : ℝ) ≤ ((L3175Wq i).toQ : ℝ) := by
  intro i
  have h : (L3175Hi i).toQ - (L3175Cq i).toQ ≤ (L3175Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3175Ctx : NLCtx L3175Cert :=
  mkCtx L3175Cert L3175Hlo L3175Hhi L3175Hwlo L3175Hwhi

/-- **The packed terminal accepts `L3175`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3175Term : pCheckTerm L3175W L3175Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3175TermPos : ∀ x ∈ L3175Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3175Ctx) L3175W_le L3175W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3175Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3175Shape pshapes_len)
    L3175Shape hpos hfoldPS L3175Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3175Bank {x : Fin 6 → ℝ} (hx : x ∈ L3175Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3175TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3176 -/

def L3176Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3176Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3176Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3176Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3176Cert : NLICert6 := mkRad2Cert L3176Lo L3176Hi L3176Cq L3176Wq

def L3176W : Fin 6 → PInt := rad2W L3176Cert

theorem L3176W_le : ∀ i, (L3176Cert.wq i).toQ ≤ (L3176W i).toQ := rad2W_le _

theorem L3176W_nonneg : ∀ i, 0 ≤ (L3176Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3176Wq i).toQ := by fin_cases i <;> norm_num [L3176Wq, QR.toQ]
  exact h

theorem L3176Shape : L3176Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3176Hlo : ∀ i, ((L3176Lo i).toQ : ℝ) ≤ ((L3176Cq i).toQ : ℝ) := by
  intro i
  have h : (L3176Lo i).toQ ≤ (L3176Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3176Hhi : ∀ i, ((L3176Cq i).toQ : ℝ) ≤ ((L3176Hi i).toQ : ℝ) := by
  intro i
  have h : (L3176Cq i).toQ ≤ (L3176Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3176Hwlo : ∀ i, ((L3176Cq i).toQ : ℝ) - ((L3176Lo i).toQ : ℝ) ≤ ((L3176Wq i).toQ : ℝ) := by
  intro i
  have h : (L3176Cq i).toQ - (L3176Lo i).toQ ≤ (L3176Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3176Hwhi : ∀ i, ((L3176Hi i).toQ : ℝ) - ((L3176Cq i).toQ : ℝ) ≤ ((L3176Wq i).toQ : ℝ) := by
  intro i
  have h : (L3176Hi i).toQ - (L3176Cq i).toQ ≤ (L3176Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3176Ctx : NLCtx L3176Cert :=
  mkCtx L3176Cert L3176Hlo L3176Hhi L3176Hwlo L3176Hwhi

/-- **The packed terminal accepts `L3176`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3176Term : pCheckTerm L3176W L3176Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3176TermPos : ∀ x ∈ L3176Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3176Ctx) L3176W_le L3176W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3176Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3176Shape pshapes_len)
    L3176Shape hpos hfoldPS L3176Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3176Bank {x : Fin 6 → ℝ} (hx : x ∈ L3176Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3176TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3177 -/

def L3177Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3177Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3177Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3177Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3177Cert : NLICert6 := mkRad2Cert L3177Lo L3177Hi L3177Cq L3177Wq

def L3177W : Fin 6 → PInt := rad2W L3177Cert

theorem L3177W_le : ∀ i, (L3177Cert.wq i).toQ ≤ (L3177W i).toQ := rad2W_le _

theorem L3177W_nonneg : ∀ i, 0 ≤ (L3177Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3177Wq i).toQ := by fin_cases i <;> norm_num [L3177Wq, QR.toQ]
  exact h

theorem L3177Shape : L3177Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3177Hlo : ∀ i, ((L3177Lo i).toQ : ℝ) ≤ ((L3177Cq i).toQ : ℝ) := by
  intro i
  have h : (L3177Lo i).toQ ≤ (L3177Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3177Hhi : ∀ i, ((L3177Cq i).toQ : ℝ) ≤ ((L3177Hi i).toQ : ℝ) := by
  intro i
  have h : (L3177Cq i).toQ ≤ (L3177Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3177Hwlo : ∀ i, ((L3177Cq i).toQ : ℝ) - ((L3177Lo i).toQ : ℝ) ≤ ((L3177Wq i).toQ : ℝ) := by
  intro i
  have h : (L3177Cq i).toQ - (L3177Lo i).toQ ≤ (L3177Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3177Hwhi : ∀ i, ((L3177Hi i).toQ : ℝ) - ((L3177Cq i).toQ : ℝ) ≤ ((L3177Wq i).toQ : ℝ) := by
  intro i
  have h : (L3177Hi i).toQ - (L3177Cq i).toQ ≤ (L3177Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3177Ctx : NLCtx L3177Cert :=
  mkCtx L3177Cert L3177Hlo L3177Hhi L3177Hwlo L3177Hwhi

/-- **The packed terminal accepts `L3177`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3177Term : pCheckTerm L3177W L3177Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3177TermPos : ∀ x ∈ L3177Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3177Ctx) L3177W_le L3177W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3177Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3177Shape pshapes_len)
    L3177Shape hpos hfoldPS L3177Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3177Bank {x : Fin 6 → ℝ} (hx : x ∈ L3177Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3177TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3178 -/

def L3178Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3178Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3178Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3178Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3178Cert : NLICert6 := mkRad2Cert L3178Lo L3178Hi L3178Cq L3178Wq

def L3178W : Fin 6 → PInt := rad2W L3178Cert

theorem L3178W_le : ∀ i, (L3178Cert.wq i).toQ ≤ (L3178W i).toQ := rad2W_le _

theorem L3178W_nonneg : ∀ i, 0 ≤ (L3178Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3178Wq i).toQ := by fin_cases i <;> norm_num [L3178Wq, QR.toQ]
  exact h

theorem L3178Shape : L3178Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3178Hlo : ∀ i, ((L3178Lo i).toQ : ℝ) ≤ ((L3178Cq i).toQ : ℝ) := by
  intro i
  have h : (L3178Lo i).toQ ≤ (L3178Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3178Hhi : ∀ i, ((L3178Cq i).toQ : ℝ) ≤ ((L3178Hi i).toQ : ℝ) := by
  intro i
  have h : (L3178Cq i).toQ ≤ (L3178Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3178Hwlo : ∀ i, ((L3178Cq i).toQ : ℝ) - ((L3178Lo i).toQ : ℝ) ≤ ((L3178Wq i).toQ : ℝ) := by
  intro i
  have h : (L3178Cq i).toQ - (L3178Lo i).toQ ≤ (L3178Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3178Hwhi : ∀ i, ((L3178Hi i).toQ : ℝ) - ((L3178Cq i).toQ : ℝ) ≤ ((L3178Wq i).toQ : ℝ) := by
  intro i
  have h : (L3178Hi i).toQ - (L3178Cq i).toQ ≤ (L3178Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3178Ctx : NLCtx L3178Cert :=
  mkCtx L3178Cert L3178Hlo L3178Hhi L3178Hwlo L3178Hwhi

/-- **The packed terminal accepts `L3178`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3178Term : pCheckTerm L3178W L3178Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3178TermPos : ∀ x ∈ L3178Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3178Ctx) L3178W_le L3178W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3178Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3178Shape pshapes_len)
    L3178Shape hpos hfoldPS L3178Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3178Bank {x : Fin 6 → ℝ} (hx : x ∈ L3178Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3178TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3179 -/

def L3179Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3179Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3179Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3179Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3179Cert : NLICert6 := mkRad2Cert L3179Lo L3179Hi L3179Cq L3179Wq

def L3179W : Fin 6 → PInt := rad2W L3179Cert

theorem L3179W_le : ∀ i, (L3179Cert.wq i).toQ ≤ (L3179W i).toQ := rad2W_le _

theorem L3179W_nonneg : ∀ i, 0 ≤ (L3179Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3179Wq i).toQ := by fin_cases i <;> norm_num [L3179Wq, QR.toQ]
  exact h

theorem L3179Shape : L3179Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3179Hlo : ∀ i, ((L3179Lo i).toQ : ℝ) ≤ ((L3179Cq i).toQ : ℝ) := by
  intro i
  have h : (L3179Lo i).toQ ≤ (L3179Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3179Hhi : ∀ i, ((L3179Cq i).toQ : ℝ) ≤ ((L3179Hi i).toQ : ℝ) := by
  intro i
  have h : (L3179Cq i).toQ ≤ (L3179Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3179Hwlo : ∀ i, ((L3179Cq i).toQ : ℝ) - ((L3179Lo i).toQ : ℝ) ≤ ((L3179Wq i).toQ : ℝ) := by
  intro i
  have h : (L3179Cq i).toQ - (L3179Lo i).toQ ≤ (L3179Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3179Hwhi : ∀ i, ((L3179Hi i).toQ : ℝ) - ((L3179Cq i).toQ : ℝ) ≤ ((L3179Wq i).toQ : ℝ) := by
  intro i
  have h : (L3179Hi i).toQ - (L3179Cq i).toQ ≤ (L3179Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3179Ctx : NLCtx L3179Cert :=
  mkCtx L3179Cert L3179Hlo L3179Hhi L3179Hwlo L3179Hwhi

/-- **The packed terminal accepts `L3179`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3179Term : pCheckTerm L3179W L3179Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3179TermPos : ∀ x ∈ L3179Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3179Ctx) L3179W_le L3179W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3179Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3179Shape pshapes_len)
    L3179Shape hpos hfoldPS L3179Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3179Bank {x : Fin 6 → ℝ} (hx : x ∈ L3179Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3179TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3180 -/

def L3180Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3180Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3180Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3180Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3180Cert : NLICert6 := mkRad2Cert L3180Lo L3180Hi L3180Cq L3180Wq

def L3180W : Fin 6 → PInt := rad2W L3180Cert

theorem L3180W_le : ∀ i, (L3180Cert.wq i).toQ ≤ (L3180W i).toQ := rad2W_le _

theorem L3180W_nonneg : ∀ i, 0 ≤ (L3180Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3180Wq i).toQ := by fin_cases i <;> norm_num [L3180Wq, QR.toQ]
  exact h

theorem L3180Shape : L3180Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3180Hlo : ∀ i, ((L3180Lo i).toQ : ℝ) ≤ ((L3180Cq i).toQ : ℝ) := by
  intro i
  have h : (L3180Lo i).toQ ≤ (L3180Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3180Hhi : ∀ i, ((L3180Cq i).toQ : ℝ) ≤ ((L3180Hi i).toQ : ℝ) := by
  intro i
  have h : (L3180Cq i).toQ ≤ (L3180Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3180Hwlo : ∀ i, ((L3180Cq i).toQ : ℝ) - ((L3180Lo i).toQ : ℝ) ≤ ((L3180Wq i).toQ : ℝ) := by
  intro i
  have h : (L3180Cq i).toQ - (L3180Lo i).toQ ≤ (L3180Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3180Hwhi : ∀ i, ((L3180Hi i).toQ : ℝ) - ((L3180Cq i).toQ : ℝ) ≤ ((L3180Wq i).toQ : ℝ) := by
  intro i
  have h : (L3180Hi i).toQ - (L3180Cq i).toQ ≤ (L3180Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3180Ctx : NLCtx L3180Cert :=
  mkCtx L3180Cert L3180Hlo L3180Hhi L3180Hwlo L3180Hwhi

/-- **The packed terminal accepts `L3180`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3180Term : pCheckTerm L3180W L3180Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3180TermPos : ∀ x ∈ L3180Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3180Ctx) L3180W_le L3180W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3180Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3180Shape pshapes_len)
    L3180Shape hpos hfoldPS L3180Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3180Bank {x : Fin 6 → ℝ} (hx : x ∈ L3180Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3180TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3181 -/

def L3181Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3181Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3181Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3181Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3181Cert : NLICert6 := mkRad2Cert L3181Lo L3181Hi L3181Cq L3181Wq

def L3181W : Fin 6 → PInt := rad2W L3181Cert

theorem L3181W_le : ∀ i, (L3181Cert.wq i).toQ ≤ (L3181W i).toQ := rad2W_le _

theorem L3181W_nonneg : ∀ i, 0 ≤ (L3181Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3181Wq i).toQ := by fin_cases i <;> norm_num [L3181Wq, QR.toQ]
  exact h

theorem L3181Shape : L3181Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3181Hlo : ∀ i, ((L3181Lo i).toQ : ℝ) ≤ ((L3181Cq i).toQ : ℝ) := by
  intro i
  have h : (L3181Lo i).toQ ≤ (L3181Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3181Hhi : ∀ i, ((L3181Cq i).toQ : ℝ) ≤ ((L3181Hi i).toQ : ℝ) := by
  intro i
  have h : (L3181Cq i).toQ ≤ (L3181Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3181Hwlo : ∀ i, ((L3181Cq i).toQ : ℝ) - ((L3181Lo i).toQ : ℝ) ≤ ((L3181Wq i).toQ : ℝ) := by
  intro i
  have h : (L3181Cq i).toQ - (L3181Lo i).toQ ≤ (L3181Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3181Hwhi : ∀ i, ((L3181Hi i).toQ : ℝ) - ((L3181Cq i).toQ : ℝ) ≤ ((L3181Wq i).toQ : ℝ) := by
  intro i
  have h : (L3181Hi i).toQ - (L3181Cq i).toQ ≤ (L3181Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3181Ctx : NLCtx L3181Cert :=
  mkCtx L3181Cert L3181Hlo L3181Hhi L3181Hwlo L3181Hwhi

/-- **The packed terminal accepts `L3181`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3181Term : pCheckTerm L3181W L3181Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3181TermPos : ∀ x ∈ L3181Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3181Ctx) L3181W_le L3181W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3181Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3181Shape pshapes_len)
    L3181Shape hpos hfoldPS L3181Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3181Bank {x : Fin 6 → ℝ} (hx : x ∈ L3181Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3181TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3182 -/

def L3182Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3182Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3182Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3182Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3182Cert : NLICert6 := mkRad2Cert L3182Lo L3182Hi L3182Cq L3182Wq

def L3182W : Fin 6 → PInt := rad2W L3182Cert

theorem L3182W_le : ∀ i, (L3182Cert.wq i).toQ ≤ (L3182W i).toQ := rad2W_le _

theorem L3182W_nonneg : ∀ i, 0 ≤ (L3182Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3182Wq i).toQ := by fin_cases i <;> norm_num [L3182Wq, QR.toQ]
  exact h

theorem L3182Shape : L3182Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3182Hlo : ∀ i, ((L3182Lo i).toQ : ℝ) ≤ ((L3182Cq i).toQ : ℝ) := by
  intro i
  have h : (L3182Lo i).toQ ≤ (L3182Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3182Hhi : ∀ i, ((L3182Cq i).toQ : ℝ) ≤ ((L3182Hi i).toQ : ℝ) := by
  intro i
  have h : (L3182Cq i).toQ ≤ (L3182Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3182Hwlo : ∀ i, ((L3182Cq i).toQ : ℝ) - ((L3182Lo i).toQ : ℝ) ≤ ((L3182Wq i).toQ : ℝ) := by
  intro i
  have h : (L3182Cq i).toQ - (L3182Lo i).toQ ≤ (L3182Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3182Hwhi : ∀ i, ((L3182Hi i).toQ : ℝ) - ((L3182Cq i).toQ : ℝ) ≤ ((L3182Wq i).toQ : ℝ) := by
  intro i
  have h : (L3182Hi i).toQ - (L3182Cq i).toQ ≤ (L3182Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3182Ctx : NLCtx L3182Cert :=
  mkCtx L3182Cert L3182Hlo L3182Hhi L3182Hwlo L3182Hwhi

/-- **The packed terminal accepts `L3182`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3182Term : pCheckTerm L3182W L3182Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3182TermPos : ∀ x ∈ L3182Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3182Ctx) L3182W_le L3182W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3182Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3182Shape pshapes_len)
    L3182Shape hpos hfoldPS L3182Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3182Bank {x : Fin 6 → ℝ} (hx : x ∈ L3182Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3182TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3183 -/

def L3183Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3183Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3183Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3183Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3183Cert : NLICert6 := mkRad2Cert L3183Lo L3183Hi L3183Cq L3183Wq

def L3183W : Fin 6 → PInt := rad2W L3183Cert

theorem L3183W_le : ∀ i, (L3183Cert.wq i).toQ ≤ (L3183W i).toQ := rad2W_le _

theorem L3183W_nonneg : ∀ i, 0 ≤ (L3183Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3183Wq i).toQ := by fin_cases i <;> norm_num [L3183Wq, QR.toQ]
  exact h

theorem L3183Shape : L3183Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3183Hlo : ∀ i, ((L3183Lo i).toQ : ℝ) ≤ ((L3183Cq i).toQ : ℝ) := by
  intro i
  have h : (L3183Lo i).toQ ≤ (L3183Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3183Hhi : ∀ i, ((L3183Cq i).toQ : ℝ) ≤ ((L3183Hi i).toQ : ℝ) := by
  intro i
  have h : (L3183Cq i).toQ ≤ (L3183Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3183Hwlo : ∀ i, ((L3183Cq i).toQ : ℝ) - ((L3183Lo i).toQ : ℝ) ≤ ((L3183Wq i).toQ : ℝ) := by
  intro i
  have h : (L3183Cq i).toQ - (L3183Lo i).toQ ≤ (L3183Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3183Hwhi : ∀ i, ((L3183Hi i).toQ : ℝ) - ((L3183Cq i).toQ : ℝ) ≤ ((L3183Wq i).toQ : ℝ) := by
  intro i
  have h : (L3183Hi i).toQ - (L3183Cq i).toQ ≤ (L3183Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3183Ctx : NLCtx L3183Cert :=
  mkCtx L3183Cert L3183Hlo L3183Hhi L3183Hwlo L3183Hwhi

/-- **The packed terminal accepts `L3183`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3183Term : pCheckTerm L3183W L3183Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3183TermPos : ∀ x ∈ L3183Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3183Ctx) L3183W_le L3183W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3183Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3183Shape pshapes_len)
    L3183Shape hpos hfoldPS L3183Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3183Bank {x : Fin 6 → ℝ} (hx : x ∈ L3183Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3183TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
