/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_070 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1120 -/

def L1120Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1120Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1120Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1120Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1120Cert : NLICert6 := mkRad2Cert L1120Lo L1120Hi L1120Cq L1120Wq

def L1120W : Fin 6 → PInt := rad2W L1120Cert

theorem L1120W_le : ∀ i, (L1120Cert.wq i).toQ ≤ (L1120W i).toQ := rad2W_le _

theorem L1120W_nonneg : ∀ i, 0 ≤ (L1120Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1120Wq i).toQ := by fin_cases i <;> norm_num [L1120Wq, QR.toQ]
  exact h

theorem L1120Shape : L1120Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1120Hlo : ∀ i, ((L1120Lo i).toQ : ℝ) ≤ ((L1120Cq i).toQ : ℝ) := by
  intro i
  have h : (L1120Lo i).toQ ≤ (L1120Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1120Hhi : ∀ i, ((L1120Cq i).toQ : ℝ) ≤ ((L1120Hi i).toQ : ℝ) := by
  intro i
  have h : (L1120Cq i).toQ ≤ (L1120Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1120Hwlo : ∀ i, ((L1120Cq i).toQ : ℝ) - ((L1120Lo i).toQ : ℝ) ≤ ((L1120Wq i).toQ : ℝ) := by
  intro i
  have h : (L1120Cq i).toQ - (L1120Lo i).toQ ≤ (L1120Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1120Hwhi : ∀ i, ((L1120Hi i).toQ : ℝ) - ((L1120Cq i).toQ : ℝ) ≤ ((L1120Wq i).toQ : ℝ) := by
  intro i
  have h : (L1120Hi i).toQ - (L1120Cq i).toQ ≤ (L1120Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1120Ctx : NLCtx L1120Cert :=
  mkCtx L1120Cert L1120Hlo L1120Hhi L1120Hwlo L1120Hwhi

/-- **The packed terminal accepts `L1120`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1120Term : pCheckTerm L1120W L1120Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1120TermPos : ∀ x ∈ L1120Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1120Ctx) L1120W_le L1120W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1120Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1120Shape pshapes_len)
    L1120Shape hpos hfoldPS L1120Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1120Bank {x : Fin 6 → ℝ} (hx : x ∈ L1120Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1120TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1121 -/

def L1121Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1121Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1121Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1121Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1121Cert : NLICert6 := mkRad2Cert L1121Lo L1121Hi L1121Cq L1121Wq

def L1121W : Fin 6 → PInt := rad2W L1121Cert

theorem L1121W_le : ∀ i, (L1121Cert.wq i).toQ ≤ (L1121W i).toQ := rad2W_le _

theorem L1121W_nonneg : ∀ i, 0 ≤ (L1121Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1121Wq i).toQ := by fin_cases i <;> norm_num [L1121Wq, QR.toQ]
  exact h

theorem L1121Shape : L1121Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1121Hlo : ∀ i, ((L1121Lo i).toQ : ℝ) ≤ ((L1121Cq i).toQ : ℝ) := by
  intro i
  have h : (L1121Lo i).toQ ≤ (L1121Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1121Hhi : ∀ i, ((L1121Cq i).toQ : ℝ) ≤ ((L1121Hi i).toQ : ℝ) := by
  intro i
  have h : (L1121Cq i).toQ ≤ (L1121Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1121Hwlo : ∀ i, ((L1121Cq i).toQ : ℝ) - ((L1121Lo i).toQ : ℝ) ≤ ((L1121Wq i).toQ : ℝ) := by
  intro i
  have h : (L1121Cq i).toQ - (L1121Lo i).toQ ≤ (L1121Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1121Hwhi : ∀ i, ((L1121Hi i).toQ : ℝ) - ((L1121Cq i).toQ : ℝ) ≤ ((L1121Wq i).toQ : ℝ) := by
  intro i
  have h : (L1121Hi i).toQ - (L1121Cq i).toQ ≤ (L1121Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1121Ctx : NLCtx L1121Cert :=
  mkCtx L1121Cert L1121Hlo L1121Hhi L1121Hwlo L1121Hwhi

/-- **The packed terminal accepts `L1121`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1121Term : pCheckTerm L1121W L1121Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1121TermPos : ∀ x ∈ L1121Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1121Ctx) L1121W_le L1121W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1121Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1121Shape pshapes_len)
    L1121Shape hpos hfoldPS L1121Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1121Bank {x : Fin 6 → ℝ} (hx : x ∈ L1121Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1121TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1122 -/

def L1122Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1122Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1122Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1122Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1122Cert : NLICert6 := mkRad2Cert L1122Lo L1122Hi L1122Cq L1122Wq

def L1122W : Fin 6 → PInt := rad2W L1122Cert

theorem L1122W_le : ∀ i, (L1122Cert.wq i).toQ ≤ (L1122W i).toQ := rad2W_le _

theorem L1122W_nonneg : ∀ i, 0 ≤ (L1122Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1122Wq i).toQ := by fin_cases i <;> norm_num [L1122Wq, QR.toQ]
  exact h

theorem L1122Shape : L1122Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1122Hlo : ∀ i, ((L1122Lo i).toQ : ℝ) ≤ ((L1122Cq i).toQ : ℝ) := by
  intro i
  have h : (L1122Lo i).toQ ≤ (L1122Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1122Hhi : ∀ i, ((L1122Cq i).toQ : ℝ) ≤ ((L1122Hi i).toQ : ℝ) := by
  intro i
  have h : (L1122Cq i).toQ ≤ (L1122Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1122Hwlo : ∀ i, ((L1122Cq i).toQ : ℝ) - ((L1122Lo i).toQ : ℝ) ≤ ((L1122Wq i).toQ : ℝ) := by
  intro i
  have h : (L1122Cq i).toQ - (L1122Lo i).toQ ≤ (L1122Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1122Hwhi : ∀ i, ((L1122Hi i).toQ : ℝ) - ((L1122Cq i).toQ : ℝ) ≤ ((L1122Wq i).toQ : ℝ) := by
  intro i
  have h : (L1122Hi i).toQ - (L1122Cq i).toQ ≤ (L1122Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1122Ctx : NLCtx L1122Cert :=
  mkCtx L1122Cert L1122Hlo L1122Hhi L1122Hwlo L1122Hwhi

/-- **The packed terminal accepts `L1122`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1122Term : pCheckTerm L1122W L1122Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1122TermPos : ∀ x ∈ L1122Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1122Ctx) L1122W_le L1122W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1122Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1122Shape pshapes_len)
    L1122Shape hpos hfoldPS L1122Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1122Bank {x : Fin 6 → ℝ} (hx : x ∈ L1122Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1122TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1123 -/

def L1123Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1123Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1123Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1123Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1123Cert : NLICert6 := mkRad2Cert L1123Lo L1123Hi L1123Cq L1123Wq

def L1123W : Fin 6 → PInt := rad2W L1123Cert

theorem L1123W_le : ∀ i, (L1123Cert.wq i).toQ ≤ (L1123W i).toQ := rad2W_le _

theorem L1123W_nonneg : ∀ i, 0 ≤ (L1123Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1123Wq i).toQ := by fin_cases i <;> norm_num [L1123Wq, QR.toQ]
  exact h

theorem L1123Shape : L1123Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1123Hlo : ∀ i, ((L1123Lo i).toQ : ℝ) ≤ ((L1123Cq i).toQ : ℝ) := by
  intro i
  have h : (L1123Lo i).toQ ≤ (L1123Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1123Hhi : ∀ i, ((L1123Cq i).toQ : ℝ) ≤ ((L1123Hi i).toQ : ℝ) := by
  intro i
  have h : (L1123Cq i).toQ ≤ (L1123Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1123Hwlo : ∀ i, ((L1123Cq i).toQ : ℝ) - ((L1123Lo i).toQ : ℝ) ≤ ((L1123Wq i).toQ : ℝ) := by
  intro i
  have h : (L1123Cq i).toQ - (L1123Lo i).toQ ≤ (L1123Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1123Hwhi : ∀ i, ((L1123Hi i).toQ : ℝ) - ((L1123Cq i).toQ : ℝ) ≤ ((L1123Wq i).toQ : ℝ) := by
  intro i
  have h : (L1123Hi i).toQ - (L1123Cq i).toQ ≤ (L1123Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1123Ctx : NLCtx L1123Cert :=
  mkCtx L1123Cert L1123Hlo L1123Hhi L1123Hwlo L1123Hwhi

/-- **The packed terminal accepts `L1123`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1123Term : pCheckTerm L1123W L1123Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1123TermPos : ∀ x ∈ L1123Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1123Ctx) L1123W_le L1123W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1123Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1123Shape pshapes_len)
    L1123Shape hpos hfoldPS L1123Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1123Bank {x : Fin 6 → ℝ} (hx : x ∈ L1123Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1123TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1124 -/

def L1124Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1124Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1124Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1124Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1124Cert : NLICert6 := mkRad2Cert L1124Lo L1124Hi L1124Cq L1124Wq

def L1124W : Fin 6 → PInt := rad2W L1124Cert

theorem L1124W_le : ∀ i, (L1124Cert.wq i).toQ ≤ (L1124W i).toQ := rad2W_le _

theorem L1124W_nonneg : ∀ i, 0 ≤ (L1124Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1124Wq i).toQ := by fin_cases i <;> norm_num [L1124Wq, QR.toQ]
  exact h

theorem L1124Shape : L1124Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1124Hlo : ∀ i, ((L1124Lo i).toQ : ℝ) ≤ ((L1124Cq i).toQ : ℝ) := by
  intro i
  have h : (L1124Lo i).toQ ≤ (L1124Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1124Hhi : ∀ i, ((L1124Cq i).toQ : ℝ) ≤ ((L1124Hi i).toQ : ℝ) := by
  intro i
  have h : (L1124Cq i).toQ ≤ (L1124Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1124Hwlo : ∀ i, ((L1124Cq i).toQ : ℝ) - ((L1124Lo i).toQ : ℝ) ≤ ((L1124Wq i).toQ : ℝ) := by
  intro i
  have h : (L1124Cq i).toQ - (L1124Lo i).toQ ≤ (L1124Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1124Hwhi : ∀ i, ((L1124Hi i).toQ : ℝ) - ((L1124Cq i).toQ : ℝ) ≤ ((L1124Wq i).toQ : ℝ) := by
  intro i
  have h : (L1124Hi i).toQ - (L1124Cq i).toQ ≤ (L1124Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1124Ctx : NLCtx L1124Cert :=
  mkCtx L1124Cert L1124Hlo L1124Hhi L1124Hwlo L1124Hwhi

/-- **The packed terminal accepts `L1124`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1124Term : pCheckTerm L1124W L1124Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1124TermPos : ∀ x ∈ L1124Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1124Ctx) L1124W_le L1124W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1124Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1124Shape pshapes_len)
    L1124Shape hpos hfoldPS L1124Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1124Bank {x : Fin 6 → ℝ} (hx : x ∈ L1124Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1124TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1125 -/

def L1125Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1125Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1125Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1125Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1125Cert : NLICert6 := mkRad2Cert L1125Lo L1125Hi L1125Cq L1125Wq

def L1125W : Fin 6 → PInt := rad2W L1125Cert

theorem L1125W_le : ∀ i, (L1125Cert.wq i).toQ ≤ (L1125W i).toQ := rad2W_le _

theorem L1125W_nonneg : ∀ i, 0 ≤ (L1125Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1125Wq i).toQ := by fin_cases i <;> norm_num [L1125Wq, QR.toQ]
  exact h

theorem L1125Shape : L1125Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1125Hlo : ∀ i, ((L1125Lo i).toQ : ℝ) ≤ ((L1125Cq i).toQ : ℝ) := by
  intro i
  have h : (L1125Lo i).toQ ≤ (L1125Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1125Hhi : ∀ i, ((L1125Cq i).toQ : ℝ) ≤ ((L1125Hi i).toQ : ℝ) := by
  intro i
  have h : (L1125Cq i).toQ ≤ (L1125Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1125Hwlo : ∀ i, ((L1125Cq i).toQ : ℝ) - ((L1125Lo i).toQ : ℝ) ≤ ((L1125Wq i).toQ : ℝ) := by
  intro i
  have h : (L1125Cq i).toQ - (L1125Lo i).toQ ≤ (L1125Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1125Hwhi : ∀ i, ((L1125Hi i).toQ : ℝ) - ((L1125Cq i).toQ : ℝ) ≤ ((L1125Wq i).toQ : ℝ) := by
  intro i
  have h : (L1125Hi i).toQ - (L1125Cq i).toQ ≤ (L1125Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1125Ctx : NLCtx L1125Cert :=
  mkCtx L1125Cert L1125Hlo L1125Hhi L1125Hwlo L1125Hwhi

/-- **The packed terminal accepts `L1125`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1125Term : pCheckTerm L1125W L1125Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1125TermPos : ∀ x ∈ L1125Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1125Ctx) L1125W_le L1125W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1125Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1125Shape pshapes_len)
    L1125Shape hpos hfoldPS L1125Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1125Bank {x : Fin 6 → ℝ} (hx : x ∈ L1125Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1125TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1126 -/

def L1126Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1126Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1126Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1126Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1126Cert : NLICert6 := mkRad2Cert L1126Lo L1126Hi L1126Cq L1126Wq

def L1126W : Fin 6 → PInt := rad2W L1126Cert

theorem L1126W_le : ∀ i, (L1126Cert.wq i).toQ ≤ (L1126W i).toQ := rad2W_le _

theorem L1126W_nonneg : ∀ i, 0 ≤ (L1126Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1126Wq i).toQ := by fin_cases i <;> norm_num [L1126Wq, QR.toQ]
  exact h

theorem L1126Shape : L1126Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1126Hlo : ∀ i, ((L1126Lo i).toQ : ℝ) ≤ ((L1126Cq i).toQ : ℝ) := by
  intro i
  have h : (L1126Lo i).toQ ≤ (L1126Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1126Hhi : ∀ i, ((L1126Cq i).toQ : ℝ) ≤ ((L1126Hi i).toQ : ℝ) := by
  intro i
  have h : (L1126Cq i).toQ ≤ (L1126Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1126Hwlo : ∀ i, ((L1126Cq i).toQ : ℝ) - ((L1126Lo i).toQ : ℝ) ≤ ((L1126Wq i).toQ : ℝ) := by
  intro i
  have h : (L1126Cq i).toQ - (L1126Lo i).toQ ≤ (L1126Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1126Hwhi : ∀ i, ((L1126Hi i).toQ : ℝ) - ((L1126Cq i).toQ : ℝ) ≤ ((L1126Wq i).toQ : ℝ) := by
  intro i
  have h : (L1126Hi i).toQ - (L1126Cq i).toQ ≤ (L1126Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1126Ctx : NLCtx L1126Cert :=
  mkCtx L1126Cert L1126Hlo L1126Hhi L1126Hwlo L1126Hwhi

/-- **The packed terminal accepts `L1126`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1126Term : pCheckTerm L1126W L1126Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1126TermPos : ∀ x ∈ L1126Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1126Ctx) L1126W_le L1126W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1126Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1126Shape pshapes_len)
    L1126Shape hpos hfoldPS L1126Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1126Bank {x : Fin 6 → ℝ} (hx : x ∈ L1126Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1126TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1127 -/

def L1127Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1127Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1127Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1127Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1127Cert : NLICert6 := mkRad2Cert L1127Lo L1127Hi L1127Cq L1127Wq

def L1127W : Fin 6 → PInt := rad2W L1127Cert

theorem L1127W_le : ∀ i, (L1127Cert.wq i).toQ ≤ (L1127W i).toQ := rad2W_le _

theorem L1127W_nonneg : ∀ i, 0 ≤ (L1127Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1127Wq i).toQ := by fin_cases i <;> norm_num [L1127Wq, QR.toQ]
  exact h

theorem L1127Shape : L1127Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1127Hlo : ∀ i, ((L1127Lo i).toQ : ℝ) ≤ ((L1127Cq i).toQ : ℝ) := by
  intro i
  have h : (L1127Lo i).toQ ≤ (L1127Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1127Hhi : ∀ i, ((L1127Cq i).toQ : ℝ) ≤ ((L1127Hi i).toQ : ℝ) := by
  intro i
  have h : (L1127Cq i).toQ ≤ (L1127Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1127Hwlo : ∀ i, ((L1127Cq i).toQ : ℝ) - ((L1127Lo i).toQ : ℝ) ≤ ((L1127Wq i).toQ : ℝ) := by
  intro i
  have h : (L1127Cq i).toQ - (L1127Lo i).toQ ≤ (L1127Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1127Hwhi : ∀ i, ((L1127Hi i).toQ : ℝ) - ((L1127Cq i).toQ : ℝ) ≤ ((L1127Wq i).toQ : ℝ) := by
  intro i
  have h : (L1127Hi i).toQ - (L1127Cq i).toQ ≤ (L1127Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1127Ctx : NLCtx L1127Cert :=
  mkCtx L1127Cert L1127Hlo L1127Hhi L1127Hwlo L1127Hwhi

/-- **The packed terminal accepts `L1127`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1127Term : pCheckTerm L1127W L1127Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1127TermPos : ∀ x ∈ L1127Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1127Ctx) L1127W_le L1127W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1127Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1127Shape pshapes_len)
    L1127Shape hpos hfoldPS L1127Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1127Bank {x : Fin 6 → ℝ} (hx : x ∈ L1127Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1127TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1128 -/

def L1128Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1128Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1128Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1128Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1128Cert : NLICert6 := mkRad2Cert L1128Lo L1128Hi L1128Cq L1128Wq

def L1128W : Fin 6 → PInt := rad2W L1128Cert

theorem L1128W_le : ∀ i, (L1128Cert.wq i).toQ ≤ (L1128W i).toQ := rad2W_le _

theorem L1128W_nonneg : ∀ i, 0 ≤ (L1128Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1128Wq i).toQ := by fin_cases i <;> norm_num [L1128Wq, QR.toQ]
  exact h

theorem L1128Shape : L1128Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1128Hlo : ∀ i, ((L1128Lo i).toQ : ℝ) ≤ ((L1128Cq i).toQ : ℝ) := by
  intro i
  have h : (L1128Lo i).toQ ≤ (L1128Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1128Hhi : ∀ i, ((L1128Cq i).toQ : ℝ) ≤ ((L1128Hi i).toQ : ℝ) := by
  intro i
  have h : (L1128Cq i).toQ ≤ (L1128Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1128Hwlo : ∀ i, ((L1128Cq i).toQ : ℝ) - ((L1128Lo i).toQ : ℝ) ≤ ((L1128Wq i).toQ : ℝ) := by
  intro i
  have h : (L1128Cq i).toQ - (L1128Lo i).toQ ≤ (L1128Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1128Hwhi : ∀ i, ((L1128Hi i).toQ : ℝ) - ((L1128Cq i).toQ : ℝ) ≤ ((L1128Wq i).toQ : ℝ) := by
  intro i
  have h : (L1128Hi i).toQ - (L1128Cq i).toQ ≤ (L1128Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1128Ctx : NLCtx L1128Cert :=
  mkCtx L1128Cert L1128Hlo L1128Hhi L1128Hwlo L1128Hwhi

/-- **The packed terminal accepts `L1128`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1128Term : pCheckTerm L1128W L1128Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1128TermPos : ∀ x ∈ L1128Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1128Ctx) L1128W_le L1128W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1128Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1128Shape pshapes_len)
    L1128Shape hpos hfoldPS L1128Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1128Bank {x : Fin 6 → ℝ} (hx : x ∈ L1128Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1128TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1129 -/

def L1129Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1129Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1129Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1129Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1129Cert : NLICert6 := mkRad2Cert L1129Lo L1129Hi L1129Cq L1129Wq

def L1129W : Fin 6 → PInt := rad2W L1129Cert

theorem L1129W_le : ∀ i, (L1129Cert.wq i).toQ ≤ (L1129W i).toQ := rad2W_le _

theorem L1129W_nonneg : ∀ i, 0 ≤ (L1129Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1129Wq i).toQ := by fin_cases i <;> norm_num [L1129Wq, QR.toQ]
  exact h

theorem L1129Shape : L1129Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1129Hlo : ∀ i, ((L1129Lo i).toQ : ℝ) ≤ ((L1129Cq i).toQ : ℝ) := by
  intro i
  have h : (L1129Lo i).toQ ≤ (L1129Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1129Hhi : ∀ i, ((L1129Cq i).toQ : ℝ) ≤ ((L1129Hi i).toQ : ℝ) := by
  intro i
  have h : (L1129Cq i).toQ ≤ (L1129Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1129Hwlo : ∀ i, ((L1129Cq i).toQ : ℝ) - ((L1129Lo i).toQ : ℝ) ≤ ((L1129Wq i).toQ : ℝ) := by
  intro i
  have h : (L1129Cq i).toQ - (L1129Lo i).toQ ≤ (L1129Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1129Hwhi : ∀ i, ((L1129Hi i).toQ : ℝ) - ((L1129Cq i).toQ : ℝ) ≤ ((L1129Wq i).toQ : ℝ) := by
  intro i
  have h : (L1129Hi i).toQ - (L1129Cq i).toQ ≤ (L1129Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1129Ctx : NLCtx L1129Cert :=
  mkCtx L1129Cert L1129Hlo L1129Hhi L1129Hwlo L1129Hwhi

/-- **The packed terminal accepts `L1129`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1129Term : pCheckTerm L1129W L1129Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1129TermPos : ∀ x ∈ L1129Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1129Ctx) L1129W_le L1129W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1129Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1129Shape pshapes_len)
    L1129Shape hpos hfoldPS L1129Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1129Bank {x : Fin 6 → ℝ} (hx : x ∈ L1129Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1129TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1130 -/

def L1130Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1130Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1130Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1130Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1130Cert : NLICert6 := mkRad2Cert L1130Lo L1130Hi L1130Cq L1130Wq

def L1130W : Fin 6 → PInt := rad2W L1130Cert

theorem L1130W_le : ∀ i, (L1130Cert.wq i).toQ ≤ (L1130W i).toQ := rad2W_le _

theorem L1130W_nonneg : ∀ i, 0 ≤ (L1130Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1130Wq i).toQ := by fin_cases i <;> norm_num [L1130Wq, QR.toQ]
  exact h

theorem L1130Shape : L1130Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1130Hlo : ∀ i, ((L1130Lo i).toQ : ℝ) ≤ ((L1130Cq i).toQ : ℝ) := by
  intro i
  have h : (L1130Lo i).toQ ≤ (L1130Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1130Hhi : ∀ i, ((L1130Cq i).toQ : ℝ) ≤ ((L1130Hi i).toQ : ℝ) := by
  intro i
  have h : (L1130Cq i).toQ ≤ (L1130Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1130Hwlo : ∀ i, ((L1130Cq i).toQ : ℝ) - ((L1130Lo i).toQ : ℝ) ≤ ((L1130Wq i).toQ : ℝ) := by
  intro i
  have h : (L1130Cq i).toQ - (L1130Lo i).toQ ≤ (L1130Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1130Hwhi : ∀ i, ((L1130Hi i).toQ : ℝ) - ((L1130Cq i).toQ : ℝ) ≤ ((L1130Wq i).toQ : ℝ) := by
  intro i
  have h : (L1130Hi i).toQ - (L1130Cq i).toQ ≤ (L1130Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1130Ctx : NLCtx L1130Cert :=
  mkCtx L1130Cert L1130Hlo L1130Hhi L1130Hwlo L1130Hwhi

/-- **The packed terminal accepts `L1130`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1130Term : pCheckTerm L1130W L1130Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1130TermPos : ∀ x ∈ L1130Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1130Ctx) L1130W_le L1130W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1130Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1130Shape pshapes_len)
    L1130Shape hpos hfoldPS L1130Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1130Bank {x : Fin 6 → ℝ} (hx : x ∈ L1130Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1130TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1131 -/

def L1131Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1131Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1131Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1131Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1131Cert : NLICert6 := mkRad2Cert L1131Lo L1131Hi L1131Cq L1131Wq

def L1131W : Fin 6 → PInt := rad2W L1131Cert

theorem L1131W_le : ∀ i, (L1131Cert.wq i).toQ ≤ (L1131W i).toQ := rad2W_le _

theorem L1131W_nonneg : ∀ i, 0 ≤ (L1131Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1131Wq i).toQ := by fin_cases i <;> norm_num [L1131Wq, QR.toQ]
  exact h

theorem L1131Shape : L1131Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1131Hlo : ∀ i, ((L1131Lo i).toQ : ℝ) ≤ ((L1131Cq i).toQ : ℝ) := by
  intro i
  have h : (L1131Lo i).toQ ≤ (L1131Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1131Hhi : ∀ i, ((L1131Cq i).toQ : ℝ) ≤ ((L1131Hi i).toQ : ℝ) := by
  intro i
  have h : (L1131Cq i).toQ ≤ (L1131Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1131Hwlo : ∀ i, ((L1131Cq i).toQ : ℝ) - ((L1131Lo i).toQ : ℝ) ≤ ((L1131Wq i).toQ : ℝ) := by
  intro i
  have h : (L1131Cq i).toQ - (L1131Lo i).toQ ≤ (L1131Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1131Hwhi : ∀ i, ((L1131Hi i).toQ : ℝ) - ((L1131Cq i).toQ : ℝ) ≤ ((L1131Wq i).toQ : ℝ) := by
  intro i
  have h : (L1131Hi i).toQ - (L1131Cq i).toQ ≤ (L1131Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1131Ctx : NLCtx L1131Cert :=
  mkCtx L1131Cert L1131Hlo L1131Hhi L1131Hwlo L1131Hwhi

/-- **The packed terminal accepts `L1131`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1131Term : pCheckTerm L1131W L1131Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1131TermPos : ∀ x ∈ L1131Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1131Ctx) L1131W_le L1131W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1131Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1131Shape pshapes_len)
    L1131Shape hpos hfoldPS L1131Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1131Bank {x : Fin 6 → ℝ} (hx : x ∈ L1131Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1131TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1132 -/

def L1132Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1132Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1132Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1132Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1132Cert : NLICert6 := mkRad2Cert L1132Lo L1132Hi L1132Cq L1132Wq

def L1132W : Fin 6 → PInt := rad2W L1132Cert

theorem L1132W_le : ∀ i, (L1132Cert.wq i).toQ ≤ (L1132W i).toQ := rad2W_le _

theorem L1132W_nonneg : ∀ i, 0 ≤ (L1132Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1132Wq i).toQ := by fin_cases i <;> norm_num [L1132Wq, QR.toQ]
  exact h

theorem L1132Shape : L1132Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1132Hlo : ∀ i, ((L1132Lo i).toQ : ℝ) ≤ ((L1132Cq i).toQ : ℝ) := by
  intro i
  have h : (L1132Lo i).toQ ≤ (L1132Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1132Hhi : ∀ i, ((L1132Cq i).toQ : ℝ) ≤ ((L1132Hi i).toQ : ℝ) := by
  intro i
  have h : (L1132Cq i).toQ ≤ (L1132Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1132Hwlo : ∀ i, ((L1132Cq i).toQ : ℝ) - ((L1132Lo i).toQ : ℝ) ≤ ((L1132Wq i).toQ : ℝ) := by
  intro i
  have h : (L1132Cq i).toQ - (L1132Lo i).toQ ≤ (L1132Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1132Hwhi : ∀ i, ((L1132Hi i).toQ : ℝ) - ((L1132Cq i).toQ : ℝ) ≤ ((L1132Wq i).toQ : ℝ) := by
  intro i
  have h : (L1132Hi i).toQ - (L1132Cq i).toQ ≤ (L1132Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1132Ctx : NLCtx L1132Cert :=
  mkCtx L1132Cert L1132Hlo L1132Hhi L1132Hwlo L1132Hwhi

/-- **The packed terminal accepts `L1132`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1132Term : pCheckTerm L1132W L1132Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1132TermPos : ∀ x ∈ L1132Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1132Ctx) L1132W_le L1132W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1132Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1132Shape pshapes_len)
    L1132Shape hpos hfoldPS L1132Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1132Bank {x : Fin 6 → ℝ} (hx : x ∈ L1132Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1132TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1133 -/

def L1133Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1133Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1133Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1133Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1133Cert : NLICert6 := mkRad2Cert L1133Lo L1133Hi L1133Cq L1133Wq

def L1133W : Fin 6 → PInt := rad2W L1133Cert

theorem L1133W_le : ∀ i, (L1133Cert.wq i).toQ ≤ (L1133W i).toQ := rad2W_le _

theorem L1133W_nonneg : ∀ i, 0 ≤ (L1133Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1133Wq i).toQ := by fin_cases i <;> norm_num [L1133Wq, QR.toQ]
  exact h

theorem L1133Shape : L1133Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1133Hlo : ∀ i, ((L1133Lo i).toQ : ℝ) ≤ ((L1133Cq i).toQ : ℝ) := by
  intro i
  have h : (L1133Lo i).toQ ≤ (L1133Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1133Hhi : ∀ i, ((L1133Cq i).toQ : ℝ) ≤ ((L1133Hi i).toQ : ℝ) := by
  intro i
  have h : (L1133Cq i).toQ ≤ (L1133Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1133Hwlo : ∀ i, ((L1133Cq i).toQ : ℝ) - ((L1133Lo i).toQ : ℝ) ≤ ((L1133Wq i).toQ : ℝ) := by
  intro i
  have h : (L1133Cq i).toQ - (L1133Lo i).toQ ≤ (L1133Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1133Hwhi : ∀ i, ((L1133Hi i).toQ : ℝ) - ((L1133Cq i).toQ : ℝ) ≤ ((L1133Wq i).toQ : ℝ) := by
  intro i
  have h : (L1133Hi i).toQ - (L1133Cq i).toQ ≤ (L1133Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1133Ctx : NLCtx L1133Cert :=
  mkCtx L1133Cert L1133Hlo L1133Hhi L1133Hwlo L1133Hwhi

/-- **The packed terminal accepts `L1133`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1133Term : pCheckTerm L1133W L1133Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1133TermPos : ∀ x ∈ L1133Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1133Ctx) L1133W_le L1133W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1133Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1133Shape pshapes_len)
    L1133Shape hpos hfoldPS L1133Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1133Bank {x : Fin 6 → ℝ} (hx : x ∈ L1133Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1133TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1134 -/

def L1134Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1134Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1134Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1134Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1134Cert : NLICert6 := mkRad2Cert L1134Lo L1134Hi L1134Cq L1134Wq

def L1134W : Fin 6 → PInt := rad2W L1134Cert

theorem L1134W_le : ∀ i, (L1134Cert.wq i).toQ ≤ (L1134W i).toQ := rad2W_le _

theorem L1134W_nonneg : ∀ i, 0 ≤ (L1134Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1134Wq i).toQ := by fin_cases i <;> norm_num [L1134Wq, QR.toQ]
  exact h

theorem L1134Shape : L1134Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1134Hlo : ∀ i, ((L1134Lo i).toQ : ℝ) ≤ ((L1134Cq i).toQ : ℝ) := by
  intro i
  have h : (L1134Lo i).toQ ≤ (L1134Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1134Hhi : ∀ i, ((L1134Cq i).toQ : ℝ) ≤ ((L1134Hi i).toQ : ℝ) := by
  intro i
  have h : (L1134Cq i).toQ ≤ (L1134Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1134Hwlo : ∀ i, ((L1134Cq i).toQ : ℝ) - ((L1134Lo i).toQ : ℝ) ≤ ((L1134Wq i).toQ : ℝ) := by
  intro i
  have h : (L1134Cq i).toQ - (L1134Lo i).toQ ≤ (L1134Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1134Hwhi : ∀ i, ((L1134Hi i).toQ : ℝ) - ((L1134Cq i).toQ : ℝ) ≤ ((L1134Wq i).toQ : ℝ) := by
  intro i
  have h : (L1134Hi i).toQ - (L1134Cq i).toQ ≤ (L1134Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1134Ctx : NLCtx L1134Cert :=
  mkCtx L1134Cert L1134Hlo L1134Hhi L1134Hwlo L1134Hwhi

/-- **The packed terminal accepts `L1134`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1134Term : pCheckTerm L1134W L1134Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1134TermPos : ∀ x ∈ L1134Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1134Ctx) L1134W_le L1134W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1134Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1134Shape pshapes_len)
    L1134Shape hpos hfoldPS L1134Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1134Bank {x : Fin 6 → ℝ} (hx : x ∈ L1134Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1134TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1135 -/

def L1135Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1135Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1135Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1135Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1135Cert : NLICert6 := mkRad2Cert L1135Lo L1135Hi L1135Cq L1135Wq

def L1135W : Fin 6 → PInt := rad2W L1135Cert

theorem L1135W_le : ∀ i, (L1135Cert.wq i).toQ ≤ (L1135W i).toQ := rad2W_le _

theorem L1135W_nonneg : ∀ i, 0 ≤ (L1135Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1135Wq i).toQ := by fin_cases i <;> norm_num [L1135Wq, QR.toQ]
  exact h

theorem L1135Shape : L1135Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1135Hlo : ∀ i, ((L1135Lo i).toQ : ℝ) ≤ ((L1135Cq i).toQ : ℝ) := by
  intro i
  have h : (L1135Lo i).toQ ≤ (L1135Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1135Hhi : ∀ i, ((L1135Cq i).toQ : ℝ) ≤ ((L1135Hi i).toQ : ℝ) := by
  intro i
  have h : (L1135Cq i).toQ ≤ (L1135Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1135Hwlo : ∀ i, ((L1135Cq i).toQ : ℝ) - ((L1135Lo i).toQ : ℝ) ≤ ((L1135Wq i).toQ : ℝ) := by
  intro i
  have h : (L1135Cq i).toQ - (L1135Lo i).toQ ≤ (L1135Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1135Hwhi : ∀ i, ((L1135Hi i).toQ : ℝ) - ((L1135Cq i).toQ : ℝ) ≤ ((L1135Wq i).toQ : ℝ) := by
  intro i
  have h : (L1135Hi i).toQ - (L1135Cq i).toQ ≤ (L1135Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1135Ctx : NLCtx L1135Cert :=
  mkCtx L1135Cert L1135Hlo L1135Hhi L1135Hwlo L1135Hwhi

/-- **The packed terminal accepts `L1135`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1135Term : pCheckTerm L1135W L1135Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1135TermPos : ∀ x ∈ L1135Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1135Ctx) L1135W_le L1135W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1135Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1135Shape pshapes_len)
    L1135Shape hpos hfoldPS L1135Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1135Bank {x : Fin 6 → ℝ} (hx : x ∈ L1135Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1135TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
