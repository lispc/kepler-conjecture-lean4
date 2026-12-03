/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_199 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3184 -/

def L3184Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3184Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3184Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3184Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3184Cert : NLICert6 := mkRad2Cert L3184Lo L3184Hi L3184Cq L3184Wq

def L3184W : Fin 6 → PInt := rad2W L3184Cert

theorem L3184W_le : ∀ i, (L3184Cert.wq i).toQ ≤ (L3184W i).toQ := rad2W_le _

theorem L3184W_nonneg : ∀ i, 0 ≤ (L3184Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3184Wq i).toQ := by fin_cases i <;> norm_num [L3184Wq, QR.toQ]
  exact h

theorem L3184Shape : L3184Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3184Hlo : ∀ i, ((L3184Lo i).toQ : ℝ) ≤ ((L3184Cq i).toQ : ℝ) := by
  intro i
  have h : (L3184Lo i).toQ ≤ (L3184Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3184Hhi : ∀ i, ((L3184Cq i).toQ : ℝ) ≤ ((L3184Hi i).toQ : ℝ) := by
  intro i
  have h : (L3184Cq i).toQ ≤ (L3184Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3184Hwlo : ∀ i, ((L3184Cq i).toQ : ℝ) - ((L3184Lo i).toQ : ℝ) ≤ ((L3184Wq i).toQ : ℝ) := by
  intro i
  have h : (L3184Cq i).toQ - (L3184Lo i).toQ ≤ (L3184Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3184Hwhi : ∀ i, ((L3184Hi i).toQ : ℝ) - ((L3184Cq i).toQ : ℝ) ≤ ((L3184Wq i).toQ : ℝ) := by
  intro i
  have h : (L3184Hi i).toQ - (L3184Cq i).toQ ≤ (L3184Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3184Ctx : NLCtx L3184Cert :=
  mkCtx L3184Cert L3184Hlo L3184Hhi L3184Hwlo L3184Hwhi

/-- **The packed terminal accepts `L3184`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3184Term : pCheckTerm L3184W L3184Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3184TermPos : ∀ x ∈ L3184Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3184Ctx) L3184W_le L3184W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3184Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3184Shape pshapes_len)
    L3184Shape hpos hfoldPS L3184Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3184Bank {x : Fin 6 → ℝ} (hx : x ∈ L3184Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3184TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3185 -/

def L3185Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3185Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3185Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3185Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3185Cert : NLICert6 := mkRad2Cert L3185Lo L3185Hi L3185Cq L3185Wq

def L3185W : Fin 6 → PInt := rad2W L3185Cert

theorem L3185W_le : ∀ i, (L3185Cert.wq i).toQ ≤ (L3185W i).toQ := rad2W_le _

theorem L3185W_nonneg : ∀ i, 0 ≤ (L3185Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3185Wq i).toQ := by fin_cases i <;> norm_num [L3185Wq, QR.toQ]
  exact h

theorem L3185Shape : L3185Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3185Hlo : ∀ i, ((L3185Lo i).toQ : ℝ) ≤ ((L3185Cq i).toQ : ℝ) := by
  intro i
  have h : (L3185Lo i).toQ ≤ (L3185Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3185Hhi : ∀ i, ((L3185Cq i).toQ : ℝ) ≤ ((L3185Hi i).toQ : ℝ) := by
  intro i
  have h : (L3185Cq i).toQ ≤ (L3185Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3185Hwlo : ∀ i, ((L3185Cq i).toQ : ℝ) - ((L3185Lo i).toQ : ℝ) ≤ ((L3185Wq i).toQ : ℝ) := by
  intro i
  have h : (L3185Cq i).toQ - (L3185Lo i).toQ ≤ (L3185Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3185Hwhi : ∀ i, ((L3185Hi i).toQ : ℝ) - ((L3185Cq i).toQ : ℝ) ≤ ((L3185Wq i).toQ : ℝ) := by
  intro i
  have h : (L3185Hi i).toQ - (L3185Cq i).toQ ≤ (L3185Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3185Ctx : NLCtx L3185Cert :=
  mkCtx L3185Cert L3185Hlo L3185Hhi L3185Hwlo L3185Hwhi

/-- **The packed terminal accepts `L3185`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3185Term : pCheckTerm L3185W L3185Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3185TermPos : ∀ x ∈ L3185Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3185Ctx) L3185W_le L3185W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3185Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3185Shape pshapes_len)
    L3185Shape hpos hfoldPS L3185Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3185Bank {x : Fin 6 → ℝ} (hx : x ∈ L3185Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3185TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3186 -/

def L3186Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3186Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3186Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3186Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3186Cert : NLICert6 := mkRad2Cert L3186Lo L3186Hi L3186Cq L3186Wq

def L3186W : Fin 6 → PInt := rad2W L3186Cert

theorem L3186W_le : ∀ i, (L3186Cert.wq i).toQ ≤ (L3186W i).toQ := rad2W_le _

theorem L3186W_nonneg : ∀ i, 0 ≤ (L3186Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3186Wq i).toQ := by fin_cases i <;> norm_num [L3186Wq, QR.toQ]
  exact h

theorem L3186Shape : L3186Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3186Hlo : ∀ i, ((L3186Lo i).toQ : ℝ) ≤ ((L3186Cq i).toQ : ℝ) := by
  intro i
  have h : (L3186Lo i).toQ ≤ (L3186Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3186Hhi : ∀ i, ((L3186Cq i).toQ : ℝ) ≤ ((L3186Hi i).toQ : ℝ) := by
  intro i
  have h : (L3186Cq i).toQ ≤ (L3186Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3186Hwlo : ∀ i, ((L3186Cq i).toQ : ℝ) - ((L3186Lo i).toQ : ℝ) ≤ ((L3186Wq i).toQ : ℝ) := by
  intro i
  have h : (L3186Cq i).toQ - (L3186Lo i).toQ ≤ (L3186Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3186Hwhi : ∀ i, ((L3186Hi i).toQ : ℝ) - ((L3186Cq i).toQ : ℝ) ≤ ((L3186Wq i).toQ : ℝ) := by
  intro i
  have h : (L3186Hi i).toQ - (L3186Cq i).toQ ≤ (L3186Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3186Ctx : NLCtx L3186Cert :=
  mkCtx L3186Cert L3186Hlo L3186Hhi L3186Hwlo L3186Hwhi

/-- **The packed terminal accepts `L3186`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3186Term : pCheckTerm L3186W L3186Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3186TermPos : ∀ x ∈ L3186Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3186Ctx) L3186W_le L3186W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3186Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3186Shape pshapes_len)
    L3186Shape hpos hfoldPS L3186Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3186Bank {x : Fin 6 → ℝ} (hx : x ∈ L3186Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3186TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3187 -/

def L3187Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3187Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3187Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3187Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3187Cert : NLICert6 := mkRad2Cert L3187Lo L3187Hi L3187Cq L3187Wq

def L3187W : Fin 6 → PInt := rad2W L3187Cert

theorem L3187W_le : ∀ i, (L3187Cert.wq i).toQ ≤ (L3187W i).toQ := rad2W_le _

theorem L3187W_nonneg : ∀ i, 0 ≤ (L3187Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3187Wq i).toQ := by fin_cases i <;> norm_num [L3187Wq, QR.toQ]
  exact h

theorem L3187Shape : L3187Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3187Hlo : ∀ i, ((L3187Lo i).toQ : ℝ) ≤ ((L3187Cq i).toQ : ℝ) := by
  intro i
  have h : (L3187Lo i).toQ ≤ (L3187Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3187Hhi : ∀ i, ((L3187Cq i).toQ : ℝ) ≤ ((L3187Hi i).toQ : ℝ) := by
  intro i
  have h : (L3187Cq i).toQ ≤ (L3187Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3187Hwlo : ∀ i, ((L3187Cq i).toQ : ℝ) - ((L3187Lo i).toQ : ℝ) ≤ ((L3187Wq i).toQ : ℝ) := by
  intro i
  have h : (L3187Cq i).toQ - (L3187Lo i).toQ ≤ (L3187Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3187Hwhi : ∀ i, ((L3187Hi i).toQ : ℝ) - ((L3187Cq i).toQ : ℝ) ≤ ((L3187Wq i).toQ : ℝ) := by
  intro i
  have h : (L3187Hi i).toQ - (L3187Cq i).toQ ≤ (L3187Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3187Ctx : NLCtx L3187Cert :=
  mkCtx L3187Cert L3187Hlo L3187Hhi L3187Hwlo L3187Hwhi

/-- **The packed terminal accepts `L3187`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3187Term : pCheckTerm L3187W L3187Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3187TermPos : ∀ x ∈ L3187Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3187Ctx) L3187W_le L3187W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3187Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3187Shape pshapes_len)
    L3187Shape hpos hfoldPS L3187Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3187Bank {x : Fin 6 → ℝ} (hx : x ∈ L3187Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3187TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3188 -/

def L3188Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3188Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3188Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3188Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3188Cert : NLICert6 := mkRad2Cert L3188Lo L3188Hi L3188Cq L3188Wq

def L3188W : Fin 6 → PInt := rad2W L3188Cert

theorem L3188W_le : ∀ i, (L3188Cert.wq i).toQ ≤ (L3188W i).toQ := rad2W_le _

theorem L3188W_nonneg : ∀ i, 0 ≤ (L3188Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3188Wq i).toQ := by fin_cases i <;> norm_num [L3188Wq, QR.toQ]
  exact h

theorem L3188Shape : L3188Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3188Hlo : ∀ i, ((L3188Lo i).toQ : ℝ) ≤ ((L3188Cq i).toQ : ℝ) := by
  intro i
  have h : (L3188Lo i).toQ ≤ (L3188Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3188Hhi : ∀ i, ((L3188Cq i).toQ : ℝ) ≤ ((L3188Hi i).toQ : ℝ) := by
  intro i
  have h : (L3188Cq i).toQ ≤ (L3188Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3188Hwlo : ∀ i, ((L3188Cq i).toQ : ℝ) - ((L3188Lo i).toQ : ℝ) ≤ ((L3188Wq i).toQ : ℝ) := by
  intro i
  have h : (L3188Cq i).toQ - (L3188Lo i).toQ ≤ (L3188Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3188Hwhi : ∀ i, ((L3188Hi i).toQ : ℝ) - ((L3188Cq i).toQ : ℝ) ≤ ((L3188Wq i).toQ : ℝ) := by
  intro i
  have h : (L3188Hi i).toQ - (L3188Cq i).toQ ≤ (L3188Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3188Ctx : NLCtx L3188Cert :=
  mkCtx L3188Cert L3188Hlo L3188Hhi L3188Hwlo L3188Hwhi

/-- **The packed terminal accepts `L3188`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3188Term : pCheckTerm L3188W L3188Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3188TermPos : ∀ x ∈ L3188Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3188Ctx) L3188W_le L3188W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3188Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3188Shape pshapes_len)
    L3188Shape hpos hfoldPS L3188Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3188Bank {x : Fin 6 → ℝ} (hx : x ∈ L3188Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3188TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3189 -/

def L3189Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3189Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3189Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3189Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3189Cert : NLICert6 := mkRad2Cert L3189Lo L3189Hi L3189Cq L3189Wq

def L3189W : Fin 6 → PInt := rad2W L3189Cert

theorem L3189W_le : ∀ i, (L3189Cert.wq i).toQ ≤ (L3189W i).toQ := rad2W_le _

theorem L3189W_nonneg : ∀ i, 0 ≤ (L3189Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3189Wq i).toQ := by fin_cases i <;> norm_num [L3189Wq, QR.toQ]
  exact h

theorem L3189Shape : L3189Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3189Hlo : ∀ i, ((L3189Lo i).toQ : ℝ) ≤ ((L3189Cq i).toQ : ℝ) := by
  intro i
  have h : (L3189Lo i).toQ ≤ (L3189Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3189Hhi : ∀ i, ((L3189Cq i).toQ : ℝ) ≤ ((L3189Hi i).toQ : ℝ) := by
  intro i
  have h : (L3189Cq i).toQ ≤ (L3189Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3189Hwlo : ∀ i, ((L3189Cq i).toQ : ℝ) - ((L3189Lo i).toQ : ℝ) ≤ ((L3189Wq i).toQ : ℝ) := by
  intro i
  have h : (L3189Cq i).toQ - (L3189Lo i).toQ ≤ (L3189Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3189Hwhi : ∀ i, ((L3189Hi i).toQ : ℝ) - ((L3189Cq i).toQ : ℝ) ≤ ((L3189Wq i).toQ : ℝ) := by
  intro i
  have h : (L3189Hi i).toQ - (L3189Cq i).toQ ≤ (L3189Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3189Ctx : NLCtx L3189Cert :=
  mkCtx L3189Cert L3189Hlo L3189Hhi L3189Hwlo L3189Hwhi

/-- **The packed terminal accepts `L3189`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3189Term : pCheckTerm L3189W L3189Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3189TermPos : ∀ x ∈ L3189Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3189Ctx) L3189W_le L3189W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3189Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3189Shape pshapes_len)
    L3189Shape hpos hfoldPS L3189Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3189Bank {x : Fin 6 → ℝ} (hx : x ∈ L3189Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3189TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3190 -/

def L3190Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3190Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3190Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(208691 : Int), 99999⟩]
def L3190Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3190Cert : NLICert6 := mkRad2Cert L3190Lo L3190Hi L3190Cq L3190Wq

def L3190W : Fin 6 → PInt := rad2W L3190Cert

theorem L3190W_le : ∀ i, (L3190Cert.wq i).toQ ≤ (L3190W i).toQ := rad2W_le _

theorem L3190W_nonneg : ∀ i, 0 ≤ (L3190Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3190Wq i).toQ := by fin_cases i <;> norm_num [L3190Wq, QR.toQ]
  exact h

theorem L3190Shape : L3190Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3190Hlo : ∀ i, ((L3190Lo i).toQ : ℝ) ≤ ((L3190Cq i).toQ : ℝ) := by
  intro i
  have h : (L3190Lo i).toQ ≤ (L3190Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3190Hhi : ∀ i, ((L3190Cq i).toQ : ℝ) ≤ ((L3190Hi i).toQ : ℝ) := by
  intro i
  have h : (L3190Cq i).toQ ≤ (L3190Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3190Hwlo : ∀ i, ((L3190Cq i).toQ : ℝ) - ((L3190Lo i).toQ : ℝ) ≤ ((L3190Wq i).toQ : ℝ) := by
  intro i
  have h : (L3190Cq i).toQ - (L3190Lo i).toQ ≤ (L3190Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3190Hwhi : ∀ i, ((L3190Hi i).toQ : ℝ) - ((L3190Cq i).toQ : ℝ) ≤ ((L3190Wq i).toQ : ℝ) := by
  intro i
  have h : (L3190Hi i).toQ - (L3190Cq i).toQ ≤ (L3190Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3190Ctx : NLCtx L3190Cert :=
  mkCtx L3190Cert L3190Hlo L3190Hhi L3190Hwlo L3190Hwhi

/-- **The packed terminal accepts `L3190`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3190Term : pCheckTerm L3190W L3190Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3190TermPos : ∀ x ∈ L3190Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3190Ctx) L3190W_le L3190W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3190Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3190Shape pshapes_len)
    L3190Shape hpos hfoldPS L3190Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3190Bank {x : Fin 6 → ℝ} (hx : x ∈ L3190Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3190TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3191 -/

def L3191Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3191Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3191Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3191Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3191Cert : NLICert6 := mkRad2Cert L3191Lo L3191Hi L3191Cq L3191Wq

def L3191W : Fin 6 → PInt := rad2W L3191Cert

theorem L3191W_le : ∀ i, (L3191Cert.wq i).toQ ≤ (L3191W i).toQ := rad2W_le _

theorem L3191W_nonneg : ∀ i, 0 ≤ (L3191Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3191Wq i).toQ := by fin_cases i <;> norm_num [L3191Wq, QR.toQ]
  exact h

theorem L3191Shape : L3191Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3191Hlo : ∀ i, ((L3191Lo i).toQ : ℝ) ≤ ((L3191Cq i).toQ : ℝ) := by
  intro i
  have h : (L3191Lo i).toQ ≤ (L3191Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3191Hhi : ∀ i, ((L3191Cq i).toQ : ℝ) ≤ ((L3191Hi i).toQ : ℝ) := by
  intro i
  have h : (L3191Cq i).toQ ≤ (L3191Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3191Hwlo : ∀ i, ((L3191Cq i).toQ : ℝ) - ((L3191Lo i).toQ : ℝ) ≤ ((L3191Wq i).toQ : ℝ) := by
  intro i
  have h : (L3191Cq i).toQ - (L3191Lo i).toQ ≤ (L3191Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3191Hwhi : ∀ i, ((L3191Hi i).toQ : ℝ) - ((L3191Cq i).toQ : ℝ) ≤ ((L3191Wq i).toQ : ℝ) := by
  intro i
  have h : (L3191Hi i).toQ - (L3191Cq i).toQ ≤ (L3191Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3191Ctx : NLCtx L3191Cert :=
  mkCtx L3191Cert L3191Hlo L3191Hhi L3191Hwlo L3191Hwhi

/-- **The packed terminal accepts `L3191`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3191Term : pCheckTerm L3191W L3191Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3191TermPos : ∀ x ∈ L3191Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3191Ctx) L3191W_le L3191W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3191Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3191Shape pshapes_len)
    L3191Shape hpos hfoldPS L3191Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3191Bank {x : Fin 6 → ℝ} (hx : x ∈ L3191Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3191TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3192 -/

def L3192Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3192Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3192Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3192Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3192Cert : NLICert6 := mkRad2Cert L3192Lo L3192Hi L3192Cq L3192Wq

def L3192W : Fin 6 → PInt := rad2W L3192Cert

theorem L3192W_le : ∀ i, (L3192Cert.wq i).toQ ≤ (L3192W i).toQ := rad2W_le _

theorem L3192W_nonneg : ∀ i, 0 ≤ (L3192Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3192Wq i).toQ := by fin_cases i <;> norm_num [L3192Wq, QR.toQ]
  exact h

theorem L3192Shape : L3192Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3192Hlo : ∀ i, ((L3192Lo i).toQ : ℝ) ≤ ((L3192Cq i).toQ : ℝ) := by
  intro i
  have h : (L3192Lo i).toQ ≤ (L3192Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3192Hhi : ∀ i, ((L3192Cq i).toQ : ℝ) ≤ ((L3192Hi i).toQ : ℝ) := by
  intro i
  have h : (L3192Cq i).toQ ≤ (L3192Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3192Hwlo : ∀ i, ((L3192Cq i).toQ : ℝ) - ((L3192Lo i).toQ : ℝ) ≤ ((L3192Wq i).toQ : ℝ) := by
  intro i
  have h : (L3192Cq i).toQ - (L3192Lo i).toQ ≤ (L3192Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3192Hwhi : ∀ i, ((L3192Hi i).toQ : ℝ) - ((L3192Cq i).toQ : ℝ) ≤ ((L3192Wq i).toQ : ℝ) := by
  intro i
  have h : (L3192Hi i).toQ - (L3192Cq i).toQ ≤ (L3192Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3192Ctx : NLCtx L3192Cert :=
  mkCtx L3192Cert L3192Hlo L3192Hhi L3192Hwlo L3192Hwhi

/-- **The packed terminal accepts `L3192`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3192Term : pCheckTerm L3192W L3192Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3192TermPos : ∀ x ∈ L3192Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3192Ctx) L3192W_le L3192W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3192Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3192Shape pshapes_len)
    L3192Shape hpos hfoldPS L3192Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3192Bank {x : Fin 6 → ℝ} (hx : x ∈ L3192Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3192TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3193 -/

def L3193Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3193Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3193Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3193Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3193Cert : NLICert6 := mkRad2Cert L3193Lo L3193Hi L3193Cq L3193Wq

def L3193W : Fin 6 → PInt := rad2W L3193Cert

theorem L3193W_le : ∀ i, (L3193Cert.wq i).toQ ≤ (L3193W i).toQ := rad2W_le _

theorem L3193W_nonneg : ∀ i, 0 ≤ (L3193Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3193Wq i).toQ := by fin_cases i <;> norm_num [L3193Wq, QR.toQ]
  exact h

theorem L3193Shape : L3193Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3193Hlo : ∀ i, ((L3193Lo i).toQ : ℝ) ≤ ((L3193Cq i).toQ : ℝ) := by
  intro i
  have h : (L3193Lo i).toQ ≤ (L3193Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3193Hhi : ∀ i, ((L3193Cq i).toQ : ℝ) ≤ ((L3193Hi i).toQ : ℝ) := by
  intro i
  have h : (L3193Cq i).toQ ≤ (L3193Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3193Hwlo : ∀ i, ((L3193Cq i).toQ : ℝ) - ((L3193Lo i).toQ : ℝ) ≤ ((L3193Wq i).toQ : ℝ) := by
  intro i
  have h : (L3193Cq i).toQ - (L3193Lo i).toQ ≤ (L3193Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3193Hwhi : ∀ i, ((L3193Hi i).toQ : ℝ) - ((L3193Cq i).toQ : ℝ) ≤ ((L3193Wq i).toQ : ℝ) := by
  intro i
  have h : (L3193Hi i).toQ - (L3193Cq i).toQ ≤ (L3193Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3193Ctx : NLCtx L3193Cert :=
  mkCtx L3193Cert L3193Hlo L3193Hhi L3193Hwlo L3193Hwhi

/-- **The packed terminal accepts `L3193`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3193Term : pCheckTerm L3193W L3193Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3193TermPos : ∀ x ∈ L3193Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3193Ctx) L3193W_le L3193W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3193Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3193Shape pshapes_len)
    L3193Shape hpos hfoldPS L3193Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3193Bank {x : Fin 6 → ℝ} (hx : x ∈ L3193Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3193TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3194 -/

def L3194Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3194Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3194Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3194Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3194Cert : NLICert6 := mkRad2Cert L3194Lo L3194Hi L3194Cq L3194Wq

def L3194W : Fin 6 → PInt := rad2W L3194Cert

theorem L3194W_le : ∀ i, (L3194Cert.wq i).toQ ≤ (L3194W i).toQ := rad2W_le _

theorem L3194W_nonneg : ∀ i, 0 ≤ (L3194Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3194Wq i).toQ := by fin_cases i <;> norm_num [L3194Wq, QR.toQ]
  exact h

theorem L3194Shape : L3194Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3194Hlo : ∀ i, ((L3194Lo i).toQ : ℝ) ≤ ((L3194Cq i).toQ : ℝ) := by
  intro i
  have h : (L3194Lo i).toQ ≤ (L3194Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3194Hhi : ∀ i, ((L3194Cq i).toQ : ℝ) ≤ ((L3194Hi i).toQ : ℝ) := by
  intro i
  have h : (L3194Cq i).toQ ≤ (L3194Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3194Hwlo : ∀ i, ((L3194Cq i).toQ : ℝ) - ((L3194Lo i).toQ : ℝ) ≤ ((L3194Wq i).toQ : ℝ) := by
  intro i
  have h : (L3194Cq i).toQ - (L3194Lo i).toQ ≤ (L3194Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3194Hwhi : ∀ i, ((L3194Hi i).toQ : ℝ) - ((L3194Cq i).toQ : ℝ) ≤ ((L3194Wq i).toQ : ℝ) := by
  intro i
  have h : (L3194Hi i).toQ - (L3194Cq i).toQ ≤ (L3194Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3194Ctx : NLCtx L3194Cert :=
  mkCtx L3194Cert L3194Hlo L3194Hhi L3194Hwlo L3194Hwhi

/-- **The packed terminal accepts `L3194`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3194Term : pCheckTerm L3194W L3194Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3194TermPos : ∀ x ∈ L3194Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3194Ctx) L3194W_le L3194W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3194Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3194Shape pshapes_len)
    L3194Shape hpos hfoldPS L3194Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3194Bank {x : Fin 6 → ℝ} (hx : x ∈ L3194Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3194TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3195 -/

def L3195Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3195Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3195Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3195Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3195Cert : NLICert6 := mkRad2Cert L3195Lo L3195Hi L3195Cq L3195Wq

def L3195W : Fin 6 → PInt := rad2W L3195Cert

theorem L3195W_le : ∀ i, (L3195Cert.wq i).toQ ≤ (L3195W i).toQ := rad2W_le _

theorem L3195W_nonneg : ∀ i, 0 ≤ (L3195Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3195Wq i).toQ := by fin_cases i <;> norm_num [L3195Wq, QR.toQ]
  exact h

theorem L3195Shape : L3195Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3195Hlo : ∀ i, ((L3195Lo i).toQ : ℝ) ≤ ((L3195Cq i).toQ : ℝ) := by
  intro i
  have h : (L3195Lo i).toQ ≤ (L3195Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3195Hhi : ∀ i, ((L3195Cq i).toQ : ℝ) ≤ ((L3195Hi i).toQ : ℝ) := by
  intro i
  have h : (L3195Cq i).toQ ≤ (L3195Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3195Hwlo : ∀ i, ((L3195Cq i).toQ : ℝ) - ((L3195Lo i).toQ : ℝ) ≤ ((L3195Wq i).toQ : ℝ) := by
  intro i
  have h : (L3195Cq i).toQ - (L3195Lo i).toQ ≤ (L3195Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3195Hwhi : ∀ i, ((L3195Hi i).toQ : ℝ) - ((L3195Cq i).toQ : ℝ) ≤ ((L3195Wq i).toQ : ℝ) := by
  intro i
  have h : (L3195Hi i).toQ - (L3195Cq i).toQ ≤ (L3195Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3195Ctx : NLCtx L3195Cert :=
  mkCtx L3195Cert L3195Hlo L3195Hhi L3195Hwlo L3195Hwhi

/-- **The packed terminal accepts `L3195`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3195Term : pCheckTerm L3195W L3195Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3195TermPos : ∀ x ∈ L3195Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3195Ctx) L3195W_le L3195W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3195Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3195Shape pshapes_len)
    L3195Shape hpos hfoldPS L3195Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3195Bank {x : Fin 6 → ℝ} (hx : x ∈ L3195Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3195TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3196 -/

def L3196Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3196Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3196Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3196Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3196Cert : NLICert6 := mkRad2Cert L3196Lo L3196Hi L3196Cq L3196Wq

def L3196W : Fin 6 → PInt := rad2W L3196Cert

theorem L3196W_le : ∀ i, (L3196Cert.wq i).toQ ≤ (L3196W i).toQ := rad2W_le _

theorem L3196W_nonneg : ∀ i, 0 ≤ (L3196Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3196Wq i).toQ := by fin_cases i <;> norm_num [L3196Wq, QR.toQ]
  exact h

theorem L3196Shape : L3196Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3196Hlo : ∀ i, ((L3196Lo i).toQ : ℝ) ≤ ((L3196Cq i).toQ : ℝ) := by
  intro i
  have h : (L3196Lo i).toQ ≤ (L3196Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3196Hhi : ∀ i, ((L3196Cq i).toQ : ℝ) ≤ ((L3196Hi i).toQ : ℝ) := by
  intro i
  have h : (L3196Cq i).toQ ≤ (L3196Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3196Hwlo : ∀ i, ((L3196Cq i).toQ : ℝ) - ((L3196Lo i).toQ : ℝ) ≤ ((L3196Wq i).toQ : ℝ) := by
  intro i
  have h : (L3196Cq i).toQ - (L3196Lo i).toQ ≤ (L3196Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3196Hwhi : ∀ i, ((L3196Hi i).toQ : ℝ) - ((L3196Cq i).toQ : ℝ) ≤ ((L3196Wq i).toQ : ℝ) := by
  intro i
  have h : (L3196Hi i).toQ - (L3196Cq i).toQ ≤ (L3196Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3196Ctx : NLCtx L3196Cert :=
  mkCtx L3196Cert L3196Hlo L3196Hhi L3196Hwlo L3196Hwhi

/-- **The packed terminal accepts `L3196`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3196Term : pCheckTerm L3196W L3196Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3196TermPos : ∀ x ∈ L3196Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3196Ctx) L3196W_le L3196W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3196Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3196Shape pshapes_len)
    L3196Shape hpos hfoldPS L3196Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3196Bank {x : Fin 6 → ℝ} (hx : x ∈ L3196Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3196TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3197 -/

def L3197Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3197Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3197Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3197Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3197Cert : NLICert6 := mkRad2Cert L3197Lo L3197Hi L3197Cq L3197Wq

def L3197W : Fin 6 → PInt := rad2W L3197Cert

theorem L3197W_le : ∀ i, (L3197Cert.wq i).toQ ≤ (L3197W i).toQ := rad2W_le _

theorem L3197W_nonneg : ∀ i, 0 ≤ (L3197Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3197Wq i).toQ := by fin_cases i <;> norm_num [L3197Wq, QR.toQ]
  exact h

theorem L3197Shape : L3197Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3197Hlo : ∀ i, ((L3197Lo i).toQ : ℝ) ≤ ((L3197Cq i).toQ : ℝ) := by
  intro i
  have h : (L3197Lo i).toQ ≤ (L3197Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3197Hhi : ∀ i, ((L3197Cq i).toQ : ℝ) ≤ ((L3197Hi i).toQ : ℝ) := by
  intro i
  have h : (L3197Cq i).toQ ≤ (L3197Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3197Hwlo : ∀ i, ((L3197Cq i).toQ : ℝ) - ((L3197Lo i).toQ : ℝ) ≤ ((L3197Wq i).toQ : ℝ) := by
  intro i
  have h : (L3197Cq i).toQ - (L3197Lo i).toQ ≤ (L3197Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3197Hwhi : ∀ i, ((L3197Hi i).toQ : ℝ) - ((L3197Cq i).toQ : ℝ) ≤ ((L3197Wq i).toQ : ℝ) := by
  intro i
  have h : (L3197Hi i).toQ - (L3197Cq i).toQ ≤ (L3197Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3197Ctx : NLCtx L3197Cert :=
  mkCtx L3197Cert L3197Hlo L3197Hhi L3197Hwlo L3197Hwhi

/-- **The packed terminal accepts `L3197`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3197Term : pCheckTerm L3197W L3197Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3197TermPos : ∀ x ∈ L3197Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3197Ctx) L3197W_le L3197W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3197Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3197Shape pshapes_len)
    L3197Shape hpos hfoldPS L3197Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3197Bank {x : Fin 6 → ℝ} (hx : x ∈ L3197Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3197TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3198 -/

def L3198Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3198Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3198Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3198Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3198Cert : NLICert6 := mkRad2Cert L3198Lo L3198Hi L3198Cq L3198Wq

def L3198W : Fin 6 → PInt := rad2W L3198Cert

theorem L3198W_le : ∀ i, (L3198Cert.wq i).toQ ≤ (L3198W i).toQ := rad2W_le _

theorem L3198W_nonneg : ∀ i, 0 ≤ (L3198Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3198Wq i).toQ := by fin_cases i <;> norm_num [L3198Wq, QR.toQ]
  exact h

theorem L3198Shape : L3198Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3198Hlo : ∀ i, ((L3198Lo i).toQ : ℝ) ≤ ((L3198Cq i).toQ : ℝ) := by
  intro i
  have h : (L3198Lo i).toQ ≤ (L3198Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3198Hhi : ∀ i, ((L3198Cq i).toQ : ℝ) ≤ ((L3198Hi i).toQ : ℝ) := by
  intro i
  have h : (L3198Cq i).toQ ≤ (L3198Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3198Hwlo : ∀ i, ((L3198Cq i).toQ : ℝ) - ((L3198Lo i).toQ : ℝ) ≤ ((L3198Wq i).toQ : ℝ) := by
  intro i
  have h : (L3198Cq i).toQ - (L3198Lo i).toQ ≤ (L3198Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3198Hwhi : ∀ i, ((L3198Hi i).toQ : ℝ) - ((L3198Cq i).toQ : ℝ) ≤ ((L3198Wq i).toQ : ℝ) := by
  intro i
  have h : (L3198Hi i).toQ - (L3198Cq i).toQ ≤ (L3198Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3198Ctx : NLCtx L3198Cert :=
  mkCtx L3198Cert L3198Hlo L3198Hhi L3198Hwlo L3198Hwhi

/-- **The packed terminal accepts `L3198`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3198Term : pCheckTerm L3198W L3198Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3198TermPos : ∀ x ∈ L3198Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3198Ctx) L3198W_le L3198W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3198Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3198Shape pshapes_len)
    L3198Shape hpos hfoldPS L3198Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3198Bank {x : Fin 6 → ℝ} (hx : x ∈ L3198Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3198TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3199 -/

def L3199Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3199Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3199Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3199Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3199Cert : NLICert6 := mkRad2Cert L3199Lo L3199Hi L3199Cq L3199Wq

def L3199W : Fin 6 → PInt := rad2W L3199Cert

theorem L3199W_le : ∀ i, (L3199Cert.wq i).toQ ≤ (L3199W i).toQ := rad2W_le _

theorem L3199W_nonneg : ∀ i, 0 ≤ (L3199Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3199Wq i).toQ := by fin_cases i <;> norm_num [L3199Wq, QR.toQ]
  exact h

theorem L3199Shape : L3199Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3199Hlo : ∀ i, ((L3199Lo i).toQ : ℝ) ≤ ((L3199Cq i).toQ : ℝ) := by
  intro i
  have h : (L3199Lo i).toQ ≤ (L3199Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3199Hhi : ∀ i, ((L3199Cq i).toQ : ℝ) ≤ ((L3199Hi i).toQ : ℝ) := by
  intro i
  have h : (L3199Cq i).toQ ≤ (L3199Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3199Hwlo : ∀ i, ((L3199Cq i).toQ : ℝ) - ((L3199Lo i).toQ : ℝ) ≤ ((L3199Wq i).toQ : ℝ) := by
  intro i
  have h : (L3199Cq i).toQ - (L3199Lo i).toQ ≤ (L3199Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3199Hwhi : ∀ i, ((L3199Hi i).toQ : ℝ) - ((L3199Cq i).toQ : ℝ) ≤ ((L3199Wq i).toQ : ℝ) := by
  intro i
  have h : (L3199Hi i).toQ - (L3199Cq i).toQ ≤ (L3199Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3199Ctx : NLCtx L3199Cert :=
  mkCtx L3199Cert L3199Hlo L3199Hhi L3199Hwlo L3199Hwhi

/-- **The packed terminal accepts `L3199`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3199Term : pCheckTerm L3199W L3199Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3199TermPos : ∀ x ∈ L3199Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3199Ctx) L3199W_le L3199W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3199Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3199Shape pshapes_len)
    L3199Shape hpos hfoldPS L3199Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3199Bank {x : Fin 6 → ℝ} (hx : x ∈ L3199Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3199TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
