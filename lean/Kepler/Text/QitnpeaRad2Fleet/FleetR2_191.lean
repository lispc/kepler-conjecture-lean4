/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_191 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3056 -/

def L3056Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3056Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3056Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3056Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3056Cert : NLICert6 := mkRad2Cert L3056Lo L3056Hi L3056Cq L3056Wq

def L3056W : Fin 6 → PInt := rad2W L3056Cert

theorem L3056W_le : ∀ i, (L3056Cert.wq i).toQ ≤ (L3056W i).toQ := rad2W_le _

theorem L3056W_nonneg : ∀ i, 0 ≤ (L3056Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3056Wq i).toQ := by fin_cases i <;> norm_num [L3056Wq, QR.toQ]
  exact h

theorem L3056Shape : L3056Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3056Hlo : ∀ i, ((L3056Lo i).toQ : ℝ) ≤ ((L3056Cq i).toQ : ℝ) := by
  intro i
  have h : (L3056Lo i).toQ ≤ (L3056Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3056Hhi : ∀ i, ((L3056Cq i).toQ : ℝ) ≤ ((L3056Hi i).toQ : ℝ) := by
  intro i
  have h : (L3056Cq i).toQ ≤ (L3056Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3056Hwlo : ∀ i, ((L3056Cq i).toQ : ℝ) - ((L3056Lo i).toQ : ℝ) ≤ ((L3056Wq i).toQ : ℝ) := by
  intro i
  have h : (L3056Cq i).toQ - (L3056Lo i).toQ ≤ (L3056Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3056Hwhi : ∀ i, ((L3056Hi i).toQ : ℝ) - ((L3056Cq i).toQ : ℝ) ≤ ((L3056Wq i).toQ : ℝ) := by
  intro i
  have h : (L3056Hi i).toQ - (L3056Cq i).toQ ≤ (L3056Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3056Ctx : NLCtx L3056Cert :=
  mkCtx L3056Cert L3056Hlo L3056Hhi L3056Hwlo L3056Hwhi

/-- **The packed terminal accepts `L3056`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3056Term : pCheckTerm L3056W L3056Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3056TermPos : ∀ x ∈ L3056Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3056Ctx) L3056W_le L3056W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3056Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3056Shape pshapes_len)
    L3056Shape hpos hfoldPS L3056Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3056Bank {x : Fin 6 → ℝ} (hx : x ∈ L3056Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3056TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3057 -/

def L3057Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3057Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3057Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3057Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3057Cert : NLICert6 := mkRad2Cert L3057Lo L3057Hi L3057Cq L3057Wq

def L3057W : Fin 6 → PInt := rad2W L3057Cert

theorem L3057W_le : ∀ i, (L3057Cert.wq i).toQ ≤ (L3057W i).toQ := rad2W_le _

theorem L3057W_nonneg : ∀ i, 0 ≤ (L3057Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3057Wq i).toQ := by fin_cases i <;> norm_num [L3057Wq, QR.toQ]
  exact h

theorem L3057Shape : L3057Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3057Hlo : ∀ i, ((L3057Lo i).toQ : ℝ) ≤ ((L3057Cq i).toQ : ℝ) := by
  intro i
  have h : (L3057Lo i).toQ ≤ (L3057Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3057Hhi : ∀ i, ((L3057Cq i).toQ : ℝ) ≤ ((L3057Hi i).toQ : ℝ) := by
  intro i
  have h : (L3057Cq i).toQ ≤ (L3057Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3057Hwlo : ∀ i, ((L3057Cq i).toQ : ℝ) - ((L3057Lo i).toQ : ℝ) ≤ ((L3057Wq i).toQ : ℝ) := by
  intro i
  have h : (L3057Cq i).toQ - (L3057Lo i).toQ ≤ (L3057Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3057Hwhi : ∀ i, ((L3057Hi i).toQ : ℝ) - ((L3057Cq i).toQ : ℝ) ≤ ((L3057Wq i).toQ : ℝ) := by
  intro i
  have h : (L3057Hi i).toQ - (L3057Cq i).toQ ≤ (L3057Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3057Ctx : NLCtx L3057Cert :=
  mkCtx L3057Cert L3057Hlo L3057Hhi L3057Hwlo L3057Hwhi

/-- **The packed terminal accepts `L3057`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3057Term : pCheckTerm L3057W L3057Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3057TermPos : ∀ x ∈ L3057Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3057Ctx) L3057W_le L3057W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3057Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3057Shape pshapes_len)
    L3057Shape hpos hfoldPS L3057Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3057Bank {x : Fin 6 → ℝ} (hx : x ∈ L3057Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3057TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3058 -/

def L3058Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3058Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3058Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3058Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3058Cert : NLICert6 := mkRad2Cert L3058Lo L3058Hi L3058Cq L3058Wq

def L3058W : Fin 6 → PInt := rad2W L3058Cert

theorem L3058W_le : ∀ i, (L3058Cert.wq i).toQ ≤ (L3058W i).toQ := rad2W_le _

theorem L3058W_nonneg : ∀ i, 0 ≤ (L3058Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3058Wq i).toQ := by fin_cases i <;> norm_num [L3058Wq, QR.toQ]
  exact h

theorem L3058Shape : L3058Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3058Hlo : ∀ i, ((L3058Lo i).toQ : ℝ) ≤ ((L3058Cq i).toQ : ℝ) := by
  intro i
  have h : (L3058Lo i).toQ ≤ (L3058Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3058Hhi : ∀ i, ((L3058Cq i).toQ : ℝ) ≤ ((L3058Hi i).toQ : ℝ) := by
  intro i
  have h : (L3058Cq i).toQ ≤ (L3058Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3058Hwlo : ∀ i, ((L3058Cq i).toQ : ℝ) - ((L3058Lo i).toQ : ℝ) ≤ ((L3058Wq i).toQ : ℝ) := by
  intro i
  have h : (L3058Cq i).toQ - (L3058Lo i).toQ ≤ (L3058Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3058Hwhi : ∀ i, ((L3058Hi i).toQ : ℝ) - ((L3058Cq i).toQ : ℝ) ≤ ((L3058Wq i).toQ : ℝ) := by
  intro i
  have h : (L3058Hi i).toQ - (L3058Cq i).toQ ≤ (L3058Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3058Ctx : NLCtx L3058Cert :=
  mkCtx L3058Cert L3058Hlo L3058Hhi L3058Hwlo L3058Hwhi

/-- **The packed terminal accepts `L3058`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3058Term : pCheckTerm L3058W L3058Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3058TermPos : ∀ x ∈ L3058Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3058Ctx) L3058W_le L3058W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3058Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3058Shape pshapes_len)
    L3058Shape hpos hfoldPS L3058Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3058Bank {x : Fin 6 → ℝ} (hx : x ∈ L3058Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3058TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3059 -/

def L3059Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3059Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3059Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3059Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3059Cert : NLICert6 := mkRad2Cert L3059Lo L3059Hi L3059Cq L3059Wq

def L3059W : Fin 6 → PInt := rad2W L3059Cert

theorem L3059W_le : ∀ i, (L3059Cert.wq i).toQ ≤ (L3059W i).toQ := rad2W_le _

theorem L3059W_nonneg : ∀ i, 0 ≤ (L3059Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3059Wq i).toQ := by fin_cases i <;> norm_num [L3059Wq, QR.toQ]
  exact h

theorem L3059Shape : L3059Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3059Hlo : ∀ i, ((L3059Lo i).toQ : ℝ) ≤ ((L3059Cq i).toQ : ℝ) := by
  intro i
  have h : (L3059Lo i).toQ ≤ (L3059Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3059Hhi : ∀ i, ((L3059Cq i).toQ : ℝ) ≤ ((L3059Hi i).toQ : ℝ) := by
  intro i
  have h : (L3059Cq i).toQ ≤ (L3059Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3059Hwlo : ∀ i, ((L3059Cq i).toQ : ℝ) - ((L3059Lo i).toQ : ℝ) ≤ ((L3059Wq i).toQ : ℝ) := by
  intro i
  have h : (L3059Cq i).toQ - (L3059Lo i).toQ ≤ (L3059Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3059Hwhi : ∀ i, ((L3059Hi i).toQ : ℝ) - ((L3059Cq i).toQ : ℝ) ≤ ((L3059Wq i).toQ : ℝ) := by
  intro i
  have h : (L3059Hi i).toQ - (L3059Cq i).toQ ≤ (L3059Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3059Ctx : NLCtx L3059Cert :=
  mkCtx L3059Cert L3059Hlo L3059Hhi L3059Hwlo L3059Hwhi

/-- **The packed terminal accepts `L3059`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3059Term : pCheckTerm L3059W L3059Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3059TermPos : ∀ x ∈ L3059Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3059Ctx) L3059W_le L3059W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3059Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3059Shape pshapes_len)
    L3059Shape hpos hfoldPS L3059Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3059Bank {x : Fin 6 → ℝ} (hx : x ∈ L3059Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3059TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3060 -/

def L3060Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3060Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3060Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3060Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3060Cert : NLICert6 := mkRad2Cert L3060Lo L3060Hi L3060Cq L3060Wq

def L3060W : Fin 6 → PInt := rad2W L3060Cert

theorem L3060W_le : ∀ i, (L3060Cert.wq i).toQ ≤ (L3060W i).toQ := rad2W_le _

theorem L3060W_nonneg : ∀ i, 0 ≤ (L3060Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3060Wq i).toQ := by fin_cases i <;> norm_num [L3060Wq, QR.toQ]
  exact h

theorem L3060Shape : L3060Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3060Hlo : ∀ i, ((L3060Lo i).toQ : ℝ) ≤ ((L3060Cq i).toQ : ℝ) := by
  intro i
  have h : (L3060Lo i).toQ ≤ (L3060Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3060Hhi : ∀ i, ((L3060Cq i).toQ : ℝ) ≤ ((L3060Hi i).toQ : ℝ) := by
  intro i
  have h : (L3060Cq i).toQ ≤ (L3060Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3060Hwlo : ∀ i, ((L3060Cq i).toQ : ℝ) - ((L3060Lo i).toQ : ℝ) ≤ ((L3060Wq i).toQ : ℝ) := by
  intro i
  have h : (L3060Cq i).toQ - (L3060Lo i).toQ ≤ (L3060Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3060Hwhi : ∀ i, ((L3060Hi i).toQ : ℝ) - ((L3060Cq i).toQ : ℝ) ≤ ((L3060Wq i).toQ : ℝ) := by
  intro i
  have h : (L3060Hi i).toQ - (L3060Cq i).toQ ≤ (L3060Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3060Ctx : NLCtx L3060Cert :=
  mkCtx L3060Cert L3060Hlo L3060Hhi L3060Hwlo L3060Hwhi

/-- **The packed terminal accepts `L3060`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3060Term : pCheckTerm L3060W L3060Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3060TermPos : ∀ x ∈ L3060Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3060Ctx) L3060W_le L3060W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3060Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3060Shape pshapes_len)
    L3060Shape hpos hfoldPS L3060Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3060Bank {x : Fin 6 → ℝ} (hx : x ∈ L3060Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3060TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3061 -/

def L3061Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3061Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3061Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3061Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3061Cert : NLICert6 := mkRad2Cert L3061Lo L3061Hi L3061Cq L3061Wq

def L3061W : Fin 6 → PInt := rad2W L3061Cert

theorem L3061W_le : ∀ i, (L3061Cert.wq i).toQ ≤ (L3061W i).toQ := rad2W_le _

theorem L3061W_nonneg : ∀ i, 0 ≤ (L3061Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3061Wq i).toQ := by fin_cases i <;> norm_num [L3061Wq, QR.toQ]
  exact h

theorem L3061Shape : L3061Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3061Hlo : ∀ i, ((L3061Lo i).toQ : ℝ) ≤ ((L3061Cq i).toQ : ℝ) := by
  intro i
  have h : (L3061Lo i).toQ ≤ (L3061Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3061Hhi : ∀ i, ((L3061Cq i).toQ : ℝ) ≤ ((L3061Hi i).toQ : ℝ) := by
  intro i
  have h : (L3061Cq i).toQ ≤ (L3061Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3061Hwlo : ∀ i, ((L3061Cq i).toQ : ℝ) - ((L3061Lo i).toQ : ℝ) ≤ ((L3061Wq i).toQ : ℝ) := by
  intro i
  have h : (L3061Cq i).toQ - (L3061Lo i).toQ ≤ (L3061Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3061Hwhi : ∀ i, ((L3061Hi i).toQ : ℝ) - ((L3061Cq i).toQ : ℝ) ≤ ((L3061Wq i).toQ : ℝ) := by
  intro i
  have h : (L3061Hi i).toQ - (L3061Cq i).toQ ≤ (L3061Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3061Ctx : NLCtx L3061Cert :=
  mkCtx L3061Cert L3061Hlo L3061Hhi L3061Hwlo L3061Hwhi

/-- **The packed terminal accepts `L3061`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3061Term : pCheckTerm L3061W L3061Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3061TermPos : ∀ x ∈ L3061Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3061Ctx) L3061W_le L3061W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3061Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3061Shape pshapes_len)
    L3061Shape hpos hfoldPS L3061Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3061Bank {x : Fin 6 → ℝ} (hx : x ∈ L3061Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3061TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3062 -/

def L3062Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3062Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3062Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3062Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3062Cert : NLICert6 := mkRad2Cert L3062Lo L3062Hi L3062Cq L3062Wq

def L3062W : Fin 6 → PInt := rad2W L3062Cert

theorem L3062W_le : ∀ i, (L3062Cert.wq i).toQ ≤ (L3062W i).toQ := rad2W_le _

theorem L3062W_nonneg : ∀ i, 0 ≤ (L3062Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3062Wq i).toQ := by fin_cases i <;> norm_num [L3062Wq, QR.toQ]
  exact h

theorem L3062Shape : L3062Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3062Hlo : ∀ i, ((L3062Lo i).toQ : ℝ) ≤ ((L3062Cq i).toQ : ℝ) := by
  intro i
  have h : (L3062Lo i).toQ ≤ (L3062Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3062Hhi : ∀ i, ((L3062Cq i).toQ : ℝ) ≤ ((L3062Hi i).toQ : ℝ) := by
  intro i
  have h : (L3062Cq i).toQ ≤ (L3062Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3062Hwlo : ∀ i, ((L3062Cq i).toQ : ℝ) - ((L3062Lo i).toQ : ℝ) ≤ ((L3062Wq i).toQ : ℝ) := by
  intro i
  have h : (L3062Cq i).toQ - (L3062Lo i).toQ ≤ (L3062Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3062Hwhi : ∀ i, ((L3062Hi i).toQ : ℝ) - ((L3062Cq i).toQ : ℝ) ≤ ((L3062Wq i).toQ : ℝ) := by
  intro i
  have h : (L3062Hi i).toQ - (L3062Cq i).toQ ≤ (L3062Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3062Ctx : NLCtx L3062Cert :=
  mkCtx L3062Cert L3062Hlo L3062Hhi L3062Hwlo L3062Hwhi

/-- **The packed terminal accepts `L3062`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3062Term : pCheckTerm L3062W L3062Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3062TermPos : ∀ x ∈ L3062Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3062Ctx) L3062W_le L3062W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3062Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3062Shape pshapes_len)
    L3062Shape hpos hfoldPS L3062Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3062Bank {x : Fin 6 → ℝ} (hx : x ∈ L3062Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3062TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3063 -/

def L3063Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3063Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3063Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3063Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3063Cert : NLICert6 := mkRad2Cert L3063Lo L3063Hi L3063Cq L3063Wq

def L3063W : Fin 6 → PInt := rad2W L3063Cert

theorem L3063W_le : ∀ i, (L3063Cert.wq i).toQ ≤ (L3063W i).toQ := rad2W_le _

theorem L3063W_nonneg : ∀ i, 0 ≤ (L3063Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3063Wq i).toQ := by fin_cases i <;> norm_num [L3063Wq, QR.toQ]
  exact h

theorem L3063Shape : L3063Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3063Hlo : ∀ i, ((L3063Lo i).toQ : ℝ) ≤ ((L3063Cq i).toQ : ℝ) := by
  intro i
  have h : (L3063Lo i).toQ ≤ (L3063Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3063Hhi : ∀ i, ((L3063Cq i).toQ : ℝ) ≤ ((L3063Hi i).toQ : ℝ) := by
  intro i
  have h : (L3063Cq i).toQ ≤ (L3063Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3063Hwlo : ∀ i, ((L3063Cq i).toQ : ℝ) - ((L3063Lo i).toQ : ℝ) ≤ ((L3063Wq i).toQ : ℝ) := by
  intro i
  have h : (L3063Cq i).toQ - (L3063Lo i).toQ ≤ (L3063Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3063Hwhi : ∀ i, ((L3063Hi i).toQ : ℝ) - ((L3063Cq i).toQ : ℝ) ≤ ((L3063Wq i).toQ : ℝ) := by
  intro i
  have h : (L3063Hi i).toQ - (L3063Cq i).toQ ≤ (L3063Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3063Ctx : NLCtx L3063Cert :=
  mkCtx L3063Cert L3063Hlo L3063Hhi L3063Hwlo L3063Hwhi

/-- **The packed terminal accepts `L3063`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3063Term : pCheckTerm L3063W L3063Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3063TermPos : ∀ x ∈ L3063Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3063Ctx) L3063W_le L3063W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3063Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3063Shape pshapes_len)
    L3063Shape hpos hfoldPS L3063Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3063Bank {x : Fin 6 → ℝ} (hx : x ∈ L3063Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3063TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3064 -/

def L3064Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3064Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3064Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3064Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3064Cert : NLICert6 := mkRad2Cert L3064Lo L3064Hi L3064Cq L3064Wq

def L3064W : Fin 6 → PInt := rad2W L3064Cert

theorem L3064W_le : ∀ i, (L3064Cert.wq i).toQ ≤ (L3064W i).toQ := rad2W_le _

theorem L3064W_nonneg : ∀ i, 0 ≤ (L3064Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3064Wq i).toQ := by fin_cases i <;> norm_num [L3064Wq, QR.toQ]
  exact h

theorem L3064Shape : L3064Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3064Hlo : ∀ i, ((L3064Lo i).toQ : ℝ) ≤ ((L3064Cq i).toQ : ℝ) := by
  intro i
  have h : (L3064Lo i).toQ ≤ (L3064Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3064Hhi : ∀ i, ((L3064Cq i).toQ : ℝ) ≤ ((L3064Hi i).toQ : ℝ) := by
  intro i
  have h : (L3064Cq i).toQ ≤ (L3064Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3064Hwlo : ∀ i, ((L3064Cq i).toQ : ℝ) - ((L3064Lo i).toQ : ℝ) ≤ ((L3064Wq i).toQ : ℝ) := by
  intro i
  have h : (L3064Cq i).toQ - (L3064Lo i).toQ ≤ (L3064Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3064Hwhi : ∀ i, ((L3064Hi i).toQ : ℝ) - ((L3064Cq i).toQ : ℝ) ≤ ((L3064Wq i).toQ : ℝ) := by
  intro i
  have h : (L3064Hi i).toQ - (L3064Cq i).toQ ≤ (L3064Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3064Ctx : NLCtx L3064Cert :=
  mkCtx L3064Cert L3064Hlo L3064Hhi L3064Hwlo L3064Hwhi

/-- **The packed terminal accepts `L3064`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3064Term : pCheckTerm L3064W L3064Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3064TermPos : ∀ x ∈ L3064Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3064Ctx) L3064W_le L3064W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3064Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3064Shape pshapes_len)
    L3064Shape hpos hfoldPS L3064Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3064Bank {x : Fin 6 → ℝ} (hx : x ∈ L3064Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3064TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3065 -/

def L3065Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3065Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3065Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3065Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3065Cert : NLICert6 := mkRad2Cert L3065Lo L3065Hi L3065Cq L3065Wq

def L3065W : Fin 6 → PInt := rad2W L3065Cert

theorem L3065W_le : ∀ i, (L3065Cert.wq i).toQ ≤ (L3065W i).toQ := rad2W_le _

theorem L3065W_nonneg : ∀ i, 0 ≤ (L3065Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3065Wq i).toQ := by fin_cases i <;> norm_num [L3065Wq, QR.toQ]
  exact h

theorem L3065Shape : L3065Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3065Hlo : ∀ i, ((L3065Lo i).toQ : ℝ) ≤ ((L3065Cq i).toQ : ℝ) := by
  intro i
  have h : (L3065Lo i).toQ ≤ (L3065Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3065Hhi : ∀ i, ((L3065Cq i).toQ : ℝ) ≤ ((L3065Hi i).toQ : ℝ) := by
  intro i
  have h : (L3065Cq i).toQ ≤ (L3065Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3065Hwlo : ∀ i, ((L3065Cq i).toQ : ℝ) - ((L3065Lo i).toQ : ℝ) ≤ ((L3065Wq i).toQ : ℝ) := by
  intro i
  have h : (L3065Cq i).toQ - (L3065Lo i).toQ ≤ (L3065Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3065Hwhi : ∀ i, ((L3065Hi i).toQ : ℝ) - ((L3065Cq i).toQ : ℝ) ≤ ((L3065Wq i).toQ : ℝ) := by
  intro i
  have h : (L3065Hi i).toQ - (L3065Cq i).toQ ≤ (L3065Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3065Ctx : NLCtx L3065Cert :=
  mkCtx L3065Cert L3065Hlo L3065Hhi L3065Hwlo L3065Hwhi

/-- **The packed terminal accepts `L3065`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3065Term : pCheckTerm L3065W L3065Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3065TermPos : ∀ x ∈ L3065Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3065Ctx) L3065W_le L3065W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3065Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3065Shape pshapes_len)
    L3065Shape hpos hfoldPS L3065Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3065Bank {x : Fin 6 → ℝ} (hx : x ∈ L3065Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3065TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3066 -/

def L3066Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3066Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3066Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3066Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3066Cert : NLICert6 := mkRad2Cert L3066Lo L3066Hi L3066Cq L3066Wq

def L3066W : Fin 6 → PInt := rad2W L3066Cert

theorem L3066W_le : ∀ i, (L3066Cert.wq i).toQ ≤ (L3066W i).toQ := rad2W_le _

theorem L3066W_nonneg : ∀ i, 0 ≤ (L3066Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3066Wq i).toQ := by fin_cases i <;> norm_num [L3066Wq, QR.toQ]
  exact h

theorem L3066Shape : L3066Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3066Hlo : ∀ i, ((L3066Lo i).toQ : ℝ) ≤ ((L3066Cq i).toQ : ℝ) := by
  intro i
  have h : (L3066Lo i).toQ ≤ (L3066Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3066Hhi : ∀ i, ((L3066Cq i).toQ : ℝ) ≤ ((L3066Hi i).toQ : ℝ) := by
  intro i
  have h : (L3066Cq i).toQ ≤ (L3066Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3066Hwlo : ∀ i, ((L3066Cq i).toQ : ℝ) - ((L3066Lo i).toQ : ℝ) ≤ ((L3066Wq i).toQ : ℝ) := by
  intro i
  have h : (L3066Cq i).toQ - (L3066Lo i).toQ ≤ (L3066Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3066Hwhi : ∀ i, ((L3066Hi i).toQ : ℝ) - ((L3066Cq i).toQ : ℝ) ≤ ((L3066Wq i).toQ : ℝ) := by
  intro i
  have h : (L3066Hi i).toQ - (L3066Cq i).toQ ≤ (L3066Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3066Ctx : NLCtx L3066Cert :=
  mkCtx L3066Cert L3066Hlo L3066Hhi L3066Hwlo L3066Hwhi

/-- **The packed terminal accepts `L3066`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3066Term : pCheckTerm L3066W L3066Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3066TermPos : ∀ x ∈ L3066Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3066Ctx) L3066W_le L3066W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3066Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3066Shape pshapes_len)
    L3066Shape hpos hfoldPS L3066Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3066Bank {x : Fin 6 → ℝ} (hx : x ∈ L3066Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3066TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3067 -/

def L3067Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3067Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3067Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L3067Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3067Cert : NLICert6 := mkRad2Cert L3067Lo L3067Hi L3067Cq L3067Wq

def L3067W : Fin 6 → PInt := rad2W L3067Cert

theorem L3067W_le : ∀ i, (L3067Cert.wq i).toQ ≤ (L3067W i).toQ := rad2W_le _

theorem L3067W_nonneg : ∀ i, 0 ≤ (L3067Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3067Wq i).toQ := by fin_cases i <;> norm_num [L3067Wq, QR.toQ]
  exact h

theorem L3067Shape : L3067Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3067Hlo : ∀ i, ((L3067Lo i).toQ : ℝ) ≤ ((L3067Cq i).toQ : ℝ) := by
  intro i
  have h : (L3067Lo i).toQ ≤ (L3067Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3067Hhi : ∀ i, ((L3067Cq i).toQ : ℝ) ≤ ((L3067Hi i).toQ : ℝ) := by
  intro i
  have h : (L3067Cq i).toQ ≤ (L3067Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3067Hwlo : ∀ i, ((L3067Cq i).toQ : ℝ) - ((L3067Lo i).toQ : ℝ) ≤ ((L3067Wq i).toQ : ℝ) := by
  intro i
  have h : (L3067Cq i).toQ - (L3067Lo i).toQ ≤ (L3067Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3067Hwhi : ∀ i, ((L3067Hi i).toQ : ℝ) - ((L3067Cq i).toQ : ℝ) ≤ ((L3067Wq i).toQ : ℝ) := by
  intro i
  have h : (L3067Hi i).toQ - (L3067Cq i).toQ ≤ (L3067Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3067Ctx : NLCtx L3067Cert :=
  mkCtx L3067Cert L3067Hlo L3067Hhi L3067Hwlo L3067Hwhi

/-- **The packed terminal accepts `L3067`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3067Term : pCheckTerm L3067W L3067Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3067TermPos : ∀ x ∈ L3067Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3067Ctx) L3067W_le L3067W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3067Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3067Shape pshapes_len)
    L3067Shape hpos hfoldPS L3067Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3067Bank {x : Fin 6 → ℝ} (hx : x ∈ L3067Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3067TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3068 -/

def L3068Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3068Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3068Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3068Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3068Cert : NLICert6 := mkRad2Cert L3068Lo L3068Hi L3068Cq L3068Wq

def L3068W : Fin 6 → PInt := rad2W L3068Cert

theorem L3068W_le : ∀ i, (L3068Cert.wq i).toQ ≤ (L3068W i).toQ := rad2W_le _

theorem L3068W_nonneg : ∀ i, 0 ≤ (L3068Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3068Wq i).toQ := by fin_cases i <;> norm_num [L3068Wq, QR.toQ]
  exact h

theorem L3068Shape : L3068Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3068Hlo : ∀ i, ((L3068Lo i).toQ : ℝ) ≤ ((L3068Cq i).toQ : ℝ) := by
  intro i
  have h : (L3068Lo i).toQ ≤ (L3068Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3068Hhi : ∀ i, ((L3068Cq i).toQ : ℝ) ≤ ((L3068Hi i).toQ : ℝ) := by
  intro i
  have h : (L3068Cq i).toQ ≤ (L3068Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3068Hwlo : ∀ i, ((L3068Cq i).toQ : ℝ) - ((L3068Lo i).toQ : ℝ) ≤ ((L3068Wq i).toQ : ℝ) := by
  intro i
  have h : (L3068Cq i).toQ - (L3068Lo i).toQ ≤ (L3068Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3068Hwhi : ∀ i, ((L3068Hi i).toQ : ℝ) - ((L3068Cq i).toQ : ℝ) ≤ ((L3068Wq i).toQ : ℝ) := by
  intro i
  have h : (L3068Hi i).toQ - (L3068Cq i).toQ ≤ (L3068Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3068Ctx : NLCtx L3068Cert :=
  mkCtx L3068Cert L3068Hlo L3068Hhi L3068Hwlo L3068Hwhi

/-- **The packed terminal accepts `L3068`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3068Term : pCheckTerm L3068W L3068Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3068TermPos : ∀ x ∈ L3068Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3068Ctx) L3068W_le L3068W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3068Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3068Shape pshapes_len)
    L3068Shape hpos hfoldPS L3068Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3068Bank {x : Fin 6 → ℝ} (hx : x ∈ L3068Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3068TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3069 -/

def L3069Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3069Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3069Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L3069Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3069Cert : NLICert6 := mkRad2Cert L3069Lo L3069Hi L3069Cq L3069Wq

def L3069W : Fin 6 → PInt := rad2W L3069Cert

theorem L3069W_le : ∀ i, (L3069Cert.wq i).toQ ≤ (L3069W i).toQ := rad2W_le _

theorem L3069W_nonneg : ∀ i, 0 ≤ (L3069Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3069Wq i).toQ := by fin_cases i <;> norm_num [L3069Wq, QR.toQ]
  exact h

theorem L3069Shape : L3069Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3069Hlo : ∀ i, ((L3069Lo i).toQ : ℝ) ≤ ((L3069Cq i).toQ : ℝ) := by
  intro i
  have h : (L3069Lo i).toQ ≤ (L3069Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3069Hhi : ∀ i, ((L3069Cq i).toQ : ℝ) ≤ ((L3069Hi i).toQ : ℝ) := by
  intro i
  have h : (L3069Cq i).toQ ≤ (L3069Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3069Hwlo : ∀ i, ((L3069Cq i).toQ : ℝ) - ((L3069Lo i).toQ : ℝ) ≤ ((L3069Wq i).toQ : ℝ) := by
  intro i
  have h : (L3069Cq i).toQ - (L3069Lo i).toQ ≤ (L3069Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3069Hwhi : ∀ i, ((L3069Hi i).toQ : ℝ) - ((L3069Cq i).toQ : ℝ) ≤ ((L3069Wq i).toQ : ℝ) := by
  intro i
  have h : (L3069Hi i).toQ - (L3069Cq i).toQ ≤ (L3069Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3069Ctx : NLCtx L3069Cert :=
  mkCtx L3069Cert L3069Hlo L3069Hhi L3069Hwlo L3069Hwhi

/-- **The packed terminal accepts `L3069`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3069Term : pCheckTerm L3069W L3069Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3069TermPos : ∀ x ∈ L3069Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3069Ctx) L3069W_le L3069W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3069Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3069Shape pshapes_len)
    L3069Shape hpos hfoldPS L3069Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3069Bank {x : Fin 6 → ℝ} (hx : x ∈ L3069Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3069TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3070 -/

def L3070Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3070Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3070Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3070Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3070Cert : NLICert6 := mkRad2Cert L3070Lo L3070Hi L3070Cq L3070Wq

def L3070W : Fin 6 → PInt := rad2W L3070Cert

theorem L3070W_le : ∀ i, (L3070Cert.wq i).toQ ≤ (L3070W i).toQ := rad2W_le _

theorem L3070W_nonneg : ∀ i, 0 ≤ (L3070Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3070Wq i).toQ := by fin_cases i <;> norm_num [L3070Wq, QR.toQ]
  exact h

theorem L3070Shape : L3070Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3070Hlo : ∀ i, ((L3070Lo i).toQ : ℝ) ≤ ((L3070Cq i).toQ : ℝ) := by
  intro i
  have h : (L3070Lo i).toQ ≤ (L3070Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3070Hhi : ∀ i, ((L3070Cq i).toQ : ℝ) ≤ ((L3070Hi i).toQ : ℝ) := by
  intro i
  have h : (L3070Cq i).toQ ≤ (L3070Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3070Hwlo : ∀ i, ((L3070Cq i).toQ : ℝ) - ((L3070Lo i).toQ : ℝ) ≤ ((L3070Wq i).toQ : ℝ) := by
  intro i
  have h : (L3070Cq i).toQ - (L3070Lo i).toQ ≤ (L3070Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3070Hwhi : ∀ i, ((L3070Hi i).toQ : ℝ) - ((L3070Cq i).toQ : ℝ) ≤ ((L3070Wq i).toQ : ℝ) := by
  intro i
  have h : (L3070Hi i).toQ - (L3070Cq i).toQ ≤ (L3070Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3070Ctx : NLCtx L3070Cert :=
  mkCtx L3070Cert L3070Hlo L3070Hhi L3070Hwlo L3070Hwhi

/-- **The packed terminal accepts `L3070`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3070Term : pCheckTerm L3070W L3070Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3070TermPos : ∀ x ∈ L3070Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3070Ctx) L3070W_le L3070W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3070Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3070Shape pshapes_len)
    L3070Shape hpos hfoldPS L3070Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3070Bank {x : Fin 6 → ℝ} (hx : x ∈ L3070Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3070TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3071 -/

def L3071Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3071Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3071Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3071Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3071Cert : NLICert6 := mkRad2Cert L3071Lo L3071Hi L3071Cq L3071Wq

def L3071W : Fin 6 → PInt := rad2W L3071Cert

theorem L3071W_le : ∀ i, (L3071Cert.wq i).toQ ≤ (L3071W i).toQ := rad2W_le _

theorem L3071W_nonneg : ∀ i, 0 ≤ (L3071Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3071Wq i).toQ := by fin_cases i <;> norm_num [L3071Wq, QR.toQ]
  exact h

theorem L3071Shape : L3071Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3071Hlo : ∀ i, ((L3071Lo i).toQ : ℝ) ≤ ((L3071Cq i).toQ : ℝ) := by
  intro i
  have h : (L3071Lo i).toQ ≤ (L3071Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3071Hhi : ∀ i, ((L3071Cq i).toQ : ℝ) ≤ ((L3071Hi i).toQ : ℝ) := by
  intro i
  have h : (L3071Cq i).toQ ≤ (L3071Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3071Hwlo : ∀ i, ((L3071Cq i).toQ : ℝ) - ((L3071Lo i).toQ : ℝ) ≤ ((L3071Wq i).toQ : ℝ) := by
  intro i
  have h : (L3071Cq i).toQ - (L3071Lo i).toQ ≤ (L3071Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3071Hwhi : ∀ i, ((L3071Hi i).toQ : ℝ) - ((L3071Cq i).toQ : ℝ) ≤ ((L3071Wq i).toQ : ℝ) := by
  intro i
  have h : (L3071Hi i).toQ - (L3071Cq i).toQ ≤ (L3071Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3071Ctx : NLCtx L3071Cert :=
  mkCtx L3071Cert L3071Hlo L3071Hhi L3071Hwlo L3071Hwhi

/-- **The packed terminal accepts `L3071`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3071Term : pCheckTerm L3071W L3071Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3071TermPos : ∀ x ∈ L3071Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3071Ctx) L3071W_le L3071W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3071Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3071Shape pshapes_len)
    L3071Shape hpos hfoldPS L3071Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3071Bank {x : Fin 6 → ℝ} (hx : x ∈ L3071Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3071TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
