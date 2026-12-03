/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_195 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3120 -/

def L3120Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3120Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3120Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3120Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3120Cert : NLICert6 := mkRad2Cert L3120Lo L3120Hi L3120Cq L3120Wq

def L3120W : Fin 6 → PInt := rad2W L3120Cert

theorem L3120W_le : ∀ i, (L3120Cert.wq i).toQ ≤ (L3120W i).toQ := rad2W_le _

theorem L3120W_nonneg : ∀ i, 0 ≤ (L3120Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3120Wq i).toQ := by fin_cases i <;> norm_num [L3120Wq, QR.toQ]
  exact h

theorem L3120Shape : L3120Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3120Hlo : ∀ i, ((L3120Lo i).toQ : ℝ) ≤ ((L3120Cq i).toQ : ℝ) := by
  intro i
  have h : (L3120Lo i).toQ ≤ (L3120Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3120Hhi : ∀ i, ((L3120Cq i).toQ : ℝ) ≤ ((L3120Hi i).toQ : ℝ) := by
  intro i
  have h : (L3120Cq i).toQ ≤ (L3120Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3120Hwlo : ∀ i, ((L3120Cq i).toQ : ℝ) - ((L3120Lo i).toQ : ℝ) ≤ ((L3120Wq i).toQ : ℝ) := by
  intro i
  have h : (L3120Cq i).toQ - (L3120Lo i).toQ ≤ (L3120Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3120Hwhi : ∀ i, ((L3120Hi i).toQ : ℝ) - ((L3120Cq i).toQ : ℝ) ≤ ((L3120Wq i).toQ : ℝ) := by
  intro i
  have h : (L3120Hi i).toQ - (L3120Cq i).toQ ≤ (L3120Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3120Ctx : NLCtx L3120Cert :=
  mkCtx L3120Cert L3120Hlo L3120Hhi L3120Hwlo L3120Hwhi

/-- **The packed terminal accepts `L3120`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3120Term : pCheckTerm L3120W L3120Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3120TermPos : ∀ x ∈ L3120Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3120Ctx) L3120W_le L3120W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3120Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3120Shape pshapes_len)
    L3120Shape hpos hfoldPS L3120Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3120Bank {x : Fin 6 → ℝ} (hx : x ∈ L3120Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3120TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3121 -/

def L3121Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3121Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3121Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3121Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3121Cert : NLICert6 := mkRad2Cert L3121Lo L3121Hi L3121Cq L3121Wq

def L3121W : Fin 6 → PInt := rad2W L3121Cert

theorem L3121W_le : ∀ i, (L3121Cert.wq i).toQ ≤ (L3121W i).toQ := rad2W_le _

theorem L3121W_nonneg : ∀ i, 0 ≤ (L3121Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3121Wq i).toQ := by fin_cases i <;> norm_num [L3121Wq, QR.toQ]
  exact h

theorem L3121Shape : L3121Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3121Hlo : ∀ i, ((L3121Lo i).toQ : ℝ) ≤ ((L3121Cq i).toQ : ℝ) := by
  intro i
  have h : (L3121Lo i).toQ ≤ (L3121Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3121Hhi : ∀ i, ((L3121Cq i).toQ : ℝ) ≤ ((L3121Hi i).toQ : ℝ) := by
  intro i
  have h : (L3121Cq i).toQ ≤ (L3121Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3121Hwlo : ∀ i, ((L3121Cq i).toQ : ℝ) - ((L3121Lo i).toQ : ℝ) ≤ ((L3121Wq i).toQ : ℝ) := by
  intro i
  have h : (L3121Cq i).toQ - (L3121Lo i).toQ ≤ (L3121Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3121Hwhi : ∀ i, ((L3121Hi i).toQ : ℝ) - ((L3121Cq i).toQ : ℝ) ≤ ((L3121Wq i).toQ : ℝ) := by
  intro i
  have h : (L3121Hi i).toQ - (L3121Cq i).toQ ≤ (L3121Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3121Ctx : NLCtx L3121Cert :=
  mkCtx L3121Cert L3121Hlo L3121Hhi L3121Hwlo L3121Hwhi

/-- **The packed terminal accepts `L3121`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3121Term : pCheckTerm L3121W L3121Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3121TermPos : ∀ x ∈ L3121Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3121Ctx) L3121W_le L3121W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3121Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3121Shape pshapes_len)
    L3121Shape hpos hfoldPS L3121Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3121Bank {x : Fin 6 → ℝ} (hx : x ∈ L3121Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3121TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3122 -/

def L3122Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3122Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3122Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3122Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3122Cert : NLICert6 := mkRad2Cert L3122Lo L3122Hi L3122Cq L3122Wq

def L3122W : Fin 6 → PInt := rad2W L3122Cert

theorem L3122W_le : ∀ i, (L3122Cert.wq i).toQ ≤ (L3122W i).toQ := rad2W_le _

theorem L3122W_nonneg : ∀ i, 0 ≤ (L3122Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3122Wq i).toQ := by fin_cases i <;> norm_num [L3122Wq, QR.toQ]
  exact h

theorem L3122Shape : L3122Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3122Hlo : ∀ i, ((L3122Lo i).toQ : ℝ) ≤ ((L3122Cq i).toQ : ℝ) := by
  intro i
  have h : (L3122Lo i).toQ ≤ (L3122Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3122Hhi : ∀ i, ((L3122Cq i).toQ : ℝ) ≤ ((L3122Hi i).toQ : ℝ) := by
  intro i
  have h : (L3122Cq i).toQ ≤ (L3122Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3122Hwlo : ∀ i, ((L3122Cq i).toQ : ℝ) - ((L3122Lo i).toQ : ℝ) ≤ ((L3122Wq i).toQ : ℝ) := by
  intro i
  have h : (L3122Cq i).toQ - (L3122Lo i).toQ ≤ (L3122Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3122Hwhi : ∀ i, ((L3122Hi i).toQ : ℝ) - ((L3122Cq i).toQ : ℝ) ≤ ((L3122Wq i).toQ : ℝ) := by
  intro i
  have h : (L3122Hi i).toQ - (L3122Cq i).toQ ≤ (L3122Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3122Ctx : NLCtx L3122Cert :=
  mkCtx L3122Cert L3122Hlo L3122Hhi L3122Hwlo L3122Hwhi

/-- **The packed terminal accepts `L3122`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3122Term : pCheckTerm L3122W L3122Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3122TermPos : ∀ x ∈ L3122Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3122Ctx) L3122W_le L3122W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3122Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3122Shape pshapes_len)
    L3122Shape hpos hfoldPS L3122Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3122Bank {x : Fin 6 → ℝ} (hx : x ∈ L3122Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3122TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3123 -/

def L3123Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3123Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3123Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3123Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3123Cert : NLICert6 := mkRad2Cert L3123Lo L3123Hi L3123Cq L3123Wq

def L3123W : Fin 6 → PInt := rad2W L3123Cert

theorem L3123W_le : ∀ i, (L3123Cert.wq i).toQ ≤ (L3123W i).toQ := rad2W_le _

theorem L3123W_nonneg : ∀ i, 0 ≤ (L3123Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3123Wq i).toQ := by fin_cases i <;> norm_num [L3123Wq, QR.toQ]
  exact h

theorem L3123Shape : L3123Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3123Hlo : ∀ i, ((L3123Lo i).toQ : ℝ) ≤ ((L3123Cq i).toQ : ℝ) := by
  intro i
  have h : (L3123Lo i).toQ ≤ (L3123Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3123Hhi : ∀ i, ((L3123Cq i).toQ : ℝ) ≤ ((L3123Hi i).toQ : ℝ) := by
  intro i
  have h : (L3123Cq i).toQ ≤ (L3123Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3123Hwlo : ∀ i, ((L3123Cq i).toQ : ℝ) - ((L3123Lo i).toQ : ℝ) ≤ ((L3123Wq i).toQ : ℝ) := by
  intro i
  have h : (L3123Cq i).toQ - (L3123Lo i).toQ ≤ (L3123Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3123Hwhi : ∀ i, ((L3123Hi i).toQ : ℝ) - ((L3123Cq i).toQ : ℝ) ≤ ((L3123Wq i).toQ : ℝ) := by
  intro i
  have h : (L3123Hi i).toQ - (L3123Cq i).toQ ≤ (L3123Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3123Ctx : NLCtx L3123Cert :=
  mkCtx L3123Cert L3123Hlo L3123Hhi L3123Hwlo L3123Hwhi

/-- **The packed terminal accepts `L3123`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3123Term : pCheckTerm L3123W L3123Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3123TermPos : ∀ x ∈ L3123Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3123Ctx) L3123W_le L3123W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3123Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3123Shape pshapes_len)
    L3123Shape hpos hfoldPS L3123Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3123Bank {x : Fin 6 → ℝ} (hx : x ∈ L3123Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3123TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3124 -/

def L3124Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3124Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3124Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3124Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3124Cert : NLICert6 := mkRad2Cert L3124Lo L3124Hi L3124Cq L3124Wq

def L3124W : Fin 6 → PInt := rad2W L3124Cert

theorem L3124W_le : ∀ i, (L3124Cert.wq i).toQ ≤ (L3124W i).toQ := rad2W_le _

theorem L3124W_nonneg : ∀ i, 0 ≤ (L3124Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3124Wq i).toQ := by fin_cases i <;> norm_num [L3124Wq, QR.toQ]
  exact h

theorem L3124Shape : L3124Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3124Hlo : ∀ i, ((L3124Lo i).toQ : ℝ) ≤ ((L3124Cq i).toQ : ℝ) := by
  intro i
  have h : (L3124Lo i).toQ ≤ (L3124Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3124Hhi : ∀ i, ((L3124Cq i).toQ : ℝ) ≤ ((L3124Hi i).toQ : ℝ) := by
  intro i
  have h : (L3124Cq i).toQ ≤ (L3124Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3124Hwlo : ∀ i, ((L3124Cq i).toQ : ℝ) - ((L3124Lo i).toQ : ℝ) ≤ ((L3124Wq i).toQ : ℝ) := by
  intro i
  have h : (L3124Cq i).toQ - (L3124Lo i).toQ ≤ (L3124Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3124Hwhi : ∀ i, ((L3124Hi i).toQ : ℝ) - ((L3124Cq i).toQ : ℝ) ≤ ((L3124Wq i).toQ : ℝ) := by
  intro i
  have h : (L3124Hi i).toQ - (L3124Cq i).toQ ≤ (L3124Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3124Ctx : NLCtx L3124Cert :=
  mkCtx L3124Cert L3124Hlo L3124Hhi L3124Hwlo L3124Hwhi

/-- **The packed terminal accepts `L3124`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3124Term : pCheckTerm L3124W L3124Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3124TermPos : ∀ x ∈ L3124Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3124Ctx) L3124W_le L3124W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3124Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3124Shape pshapes_len)
    L3124Shape hpos hfoldPS L3124Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3124Bank {x : Fin 6 → ℝ} (hx : x ∈ L3124Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3124TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3125 -/

def L3125Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3125Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3125Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3125Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3125Cert : NLICert6 := mkRad2Cert L3125Lo L3125Hi L3125Cq L3125Wq

def L3125W : Fin 6 → PInt := rad2W L3125Cert

theorem L3125W_le : ∀ i, (L3125Cert.wq i).toQ ≤ (L3125W i).toQ := rad2W_le _

theorem L3125W_nonneg : ∀ i, 0 ≤ (L3125Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3125Wq i).toQ := by fin_cases i <;> norm_num [L3125Wq, QR.toQ]
  exact h

theorem L3125Shape : L3125Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3125Hlo : ∀ i, ((L3125Lo i).toQ : ℝ) ≤ ((L3125Cq i).toQ : ℝ) := by
  intro i
  have h : (L3125Lo i).toQ ≤ (L3125Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3125Hhi : ∀ i, ((L3125Cq i).toQ : ℝ) ≤ ((L3125Hi i).toQ : ℝ) := by
  intro i
  have h : (L3125Cq i).toQ ≤ (L3125Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3125Hwlo : ∀ i, ((L3125Cq i).toQ : ℝ) - ((L3125Lo i).toQ : ℝ) ≤ ((L3125Wq i).toQ : ℝ) := by
  intro i
  have h : (L3125Cq i).toQ - (L3125Lo i).toQ ≤ (L3125Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3125Hwhi : ∀ i, ((L3125Hi i).toQ : ℝ) - ((L3125Cq i).toQ : ℝ) ≤ ((L3125Wq i).toQ : ℝ) := by
  intro i
  have h : (L3125Hi i).toQ - (L3125Cq i).toQ ≤ (L3125Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3125Ctx : NLCtx L3125Cert :=
  mkCtx L3125Cert L3125Hlo L3125Hhi L3125Hwlo L3125Hwhi

/-- **The packed terminal accepts `L3125`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3125Term : pCheckTerm L3125W L3125Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3125TermPos : ∀ x ∈ L3125Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3125Ctx) L3125W_le L3125W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3125Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3125Shape pshapes_len)
    L3125Shape hpos hfoldPS L3125Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3125Bank {x : Fin 6 → ℝ} (hx : x ∈ L3125Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3125TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3126 -/

def L3126Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3126Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3126Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3126Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3126Cert : NLICert6 := mkRad2Cert L3126Lo L3126Hi L3126Cq L3126Wq

def L3126W : Fin 6 → PInt := rad2W L3126Cert

theorem L3126W_le : ∀ i, (L3126Cert.wq i).toQ ≤ (L3126W i).toQ := rad2W_le _

theorem L3126W_nonneg : ∀ i, 0 ≤ (L3126Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3126Wq i).toQ := by fin_cases i <;> norm_num [L3126Wq, QR.toQ]
  exact h

theorem L3126Shape : L3126Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3126Hlo : ∀ i, ((L3126Lo i).toQ : ℝ) ≤ ((L3126Cq i).toQ : ℝ) := by
  intro i
  have h : (L3126Lo i).toQ ≤ (L3126Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3126Hhi : ∀ i, ((L3126Cq i).toQ : ℝ) ≤ ((L3126Hi i).toQ : ℝ) := by
  intro i
  have h : (L3126Cq i).toQ ≤ (L3126Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3126Hwlo : ∀ i, ((L3126Cq i).toQ : ℝ) - ((L3126Lo i).toQ : ℝ) ≤ ((L3126Wq i).toQ : ℝ) := by
  intro i
  have h : (L3126Cq i).toQ - (L3126Lo i).toQ ≤ (L3126Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3126Hwhi : ∀ i, ((L3126Hi i).toQ : ℝ) - ((L3126Cq i).toQ : ℝ) ≤ ((L3126Wq i).toQ : ℝ) := by
  intro i
  have h : (L3126Hi i).toQ - (L3126Cq i).toQ ≤ (L3126Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3126Ctx : NLCtx L3126Cert :=
  mkCtx L3126Cert L3126Hlo L3126Hhi L3126Hwlo L3126Hwhi

/-- **The packed terminal accepts `L3126`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3126Term : pCheckTerm L3126W L3126Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3126TermPos : ∀ x ∈ L3126Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3126Ctx) L3126W_le L3126W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3126Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3126Shape pshapes_len)
    L3126Shape hpos hfoldPS L3126Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3126Bank {x : Fin 6 → ℝ} (hx : x ∈ L3126Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3126TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3127 -/

def L3127Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3127Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3127Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3127Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3127Cert : NLICert6 := mkRad2Cert L3127Lo L3127Hi L3127Cq L3127Wq

def L3127W : Fin 6 → PInt := rad2W L3127Cert

theorem L3127W_le : ∀ i, (L3127Cert.wq i).toQ ≤ (L3127W i).toQ := rad2W_le _

theorem L3127W_nonneg : ∀ i, 0 ≤ (L3127Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3127Wq i).toQ := by fin_cases i <;> norm_num [L3127Wq, QR.toQ]
  exact h

theorem L3127Shape : L3127Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3127Hlo : ∀ i, ((L3127Lo i).toQ : ℝ) ≤ ((L3127Cq i).toQ : ℝ) := by
  intro i
  have h : (L3127Lo i).toQ ≤ (L3127Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3127Hhi : ∀ i, ((L3127Cq i).toQ : ℝ) ≤ ((L3127Hi i).toQ : ℝ) := by
  intro i
  have h : (L3127Cq i).toQ ≤ (L3127Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3127Hwlo : ∀ i, ((L3127Cq i).toQ : ℝ) - ((L3127Lo i).toQ : ℝ) ≤ ((L3127Wq i).toQ : ℝ) := by
  intro i
  have h : (L3127Cq i).toQ - (L3127Lo i).toQ ≤ (L3127Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3127Hwhi : ∀ i, ((L3127Hi i).toQ : ℝ) - ((L3127Cq i).toQ : ℝ) ≤ ((L3127Wq i).toQ : ℝ) := by
  intro i
  have h : (L3127Hi i).toQ - (L3127Cq i).toQ ≤ (L3127Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3127Ctx : NLCtx L3127Cert :=
  mkCtx L3127Cert L3127Hlo L3127Hhi L3127Hwlo L3127Hwhi

/-- **The packed terminal accepts `L3127`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3127Term : pCheckTerm L3127W L3127Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3127TermPos : ∀ x ∈ L3127Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3127Ctx) L3127W_le L3127W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3127Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3127Shape pshapes_len)
    L3127Shape hpos hfoldPS L3127Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3127Bank {x : Fin 6 → ℝ} (hx : x ∈ L3127Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3127TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3128 -/

def L3128Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3128Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3128Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3128Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3128Cert : NLICert6 := mkRad2Cert L3128Lo L3128Hi L3128Cq L3128Wq

def L3128W : Fin 6 → PInt := rad2W L3128Cert

theorem L3128W_le : ∀ i, (L3128Cert.wq i).toQ ≤ (L3128W i).toQ := rad2W_le _

theorem L3128W_nonneg : ∀ i, 0 ≤ (L3128Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3128Wq i).toQ := by fin_cases i <;> norm_num [L3128Wq, QR.toQ]
  exact h

theorem L3128Shape : L3128Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3128Hlo : ∀ i, ((L3128Lo i).toQ : ℝ) ≤ ((L3128Cq i).toQ : ℝ) := by
  intro i
  have h : (L3128Lo i).toQ ≤ (L3128Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3128Hhi : ∀ i, ((L3128Cq i).toQ : ℝ) ≤ ((L3128Hi i).toQ : ℝ) := by
  intro i
  have h : (L3128Cq i).toQ ≤ (L3128Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3128Hwlo : ∀ i, ((L3128Cq i).toQ : ℝ) - ((L3128Lo i).toQ : ℝ) ≤ ((L3128Wq i).toQ : ℝ) := by
  intro i
  have h : (L3128Cq i).toQ - (L3128Lo i).toQ ≤ (L3128Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3128Hwhi : ∀ i, ((L3128Hi i).toQ : ℝ) - ((L3128Cq i).toQ : ℝ) ≤ ((L3128Wq i).toQ : ℝ) := by
  intro i
  have h : (L3128Hi i).toQ - (L3128Cq i).toQ ≤ (L3128Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3128Ctx : NLCtx L3128Cert :=
  mkCtx L3128Cert L3128Hlo L3128Hhi L3128Hwlo L3128Hwhi

/-- **The packed terminal accepts `L3128`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3128Term : pCheckTerm L3128W L3128Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3128TermPos : ∀ x ∈ L3128Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3128Ctx) L3128W_le L3128W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3128Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3128Shape pshapes_len)
    L3128Shape hpos hfoldPS L3128Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3128Bank {x : Fin 6 → ℝ} (hx : x ∈ L3128Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3128TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3129 -/

def L3129Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3129Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3129Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3129Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3129Cert : NLICert6 := mkRad2Cert L3129Lo L3129Hi L3129Cq L3129Wq

def L3129W : Fin 6 → PInt := rad2W L3129Cert

theorem L3129W_le : ∀ i, (L3129Cert.wq i).toQ ≤ (L3129W i).toQ := rad2W_le _

theorem L3129W_nonneg : ∀ i, 0 ≤ (L3129Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3129Wq i).toQ := by fin_cases i <;> norm_num [L3129Wq, QR.toQ]
  exact h

theorem L3129Shape : L3129Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3129Hlo : ∀ i, ((L3129Lo i).toQ : ℝ) ≤ ((L3129Cq i).toQ : ℝ) := by
  intro i
  have h : (L3129Lo i).toQ ≤ (L3129Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3129Hhi : ∀ i, ((L3129Cq i).toQ : ℝ) ≤ ((L3129Hi i).toQ : ℝ) := by
  intro i
  have h : (L3129Cq i).toQ ≤ (L3129Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3129Hwlo : ∀ i, ((L3129Cq i).toQ : ℝ) - ((L3129Lo i).toQ : ℝ) ≤ ((L3129Wq i).toQ : ℝ) := by
  intro i
  have h : (L3129Cq i).toQ - (L3129Lo i).toQ ≤ (L3129Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3129Hwhi : ∀ i, ((L3129Hi i).toQ : ℝ) - ((L3129Cq i).toQ : ℝ) ≤ ((L3129Wq i).toQ : ℝ) := by
  intro i
  have h : (L3129Hi i).toQ - (L3129Cq i).toQ ≤ (L3129Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3129Ctx : NLCtx L3129Cert :=
  mkCtx L3129Cert L3129Hlo L3129Hhi L3129Hwlo L3129Hwhi

/-- **The packed terminal accepts `L3129`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3129Term : pCheckTerm L3129W L3129Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3129TermPos : ∀ x ∈ L3129Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3129Ctx) L3129W_le L3129W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3129Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3129Shape pshapes_len)
    L3129Shape hpos hfoldPS L3129Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3129Bank {x : Fin 6 → ℝ} (hx : x ∈ L3129Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3129TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3130 -/

def L3130Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3130Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3130Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3130Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3130Cert : NLICert6 := mkRad2Cert L3130Lo L3130Hi L3130Cq L3130Wq

def L3130W : Fin 6 → PInt := rad2W L3130Cert

theorem L3130W_le : ∀ i, (L3130Cert.wq i).toQ ≤ (L3130W i).toQ := rad2W_le _

theorem L3130W_nonneg : ∀ i, 0 ≤ (L3130Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3130Wq i).toQ := by fin_cases i <;> norm_num [L3130Wq, QR.toQ]
  exact h

theorem L3130Shape : L3130Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3130Hlo : ∀ i, ((L3130Lo i).toQ : ℝ) ≤ ((L3130Cq i).toQ : ℝ) := by
  intro i
  have h : (L3130Lo i).toQ ≤ (L3130Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3130Hhi : ∀ i, ((L3130Cq i).toQ : ℝ) ≤ ((L3130Hi i).toQ : ℝ) := by
  intro i
  have h : (L3130Cq i).toQ ≤ (L3130Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3130Hwlo : ∀ i, ((L3130Cq i).toQ : ℝ) - ((L3130Lo i).toQ : ℝ) ≤ ((L3130Wq i).toQ : ℝ) := by
  intro i
  have h : (L3130Cq i).toQ - (L3130Lo i).toQ ≤ (L3130Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3130Hwhi : ∀ i, ((L3130Hi i).toQ : ℝ) - ((L3130Cq i).toQ : ℝ) ≤ ((L3130Wq i).toQ : ℝ) := by
  intro i
  have h : (L3130Hi i).toQ - (L3130Cq i).toQ ≤ (L3130Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3130Ctx : NLCtx L3130Cert :=
  mkCtx L3130Cert L3130Hlo L3130Hhi L3130Hwlo L3130Hwhi

/-- **The packed terminal accepts `L3130`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3130Term : pCheckTerm L3130W L3130Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3130TermPos : ∀ x ∈ L3130Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3130Ctx) L3130W_le L3130W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3130Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3130Shape pshapes_len)
    L3130Shape hpos hfoldPS L3130Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3130Bank {x : Fin 6 → ℝ} (hx : x ∈ L3130Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3130TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3131 -/

def L3131Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3131Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3131Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3131Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3131Cert : NLICert6 := mkRad2Cert L3131Lo L3131Hi L3131Cq L3131Wq

def L3131W : Fin 6 → PInt := rad2W L3131Cert

theorem L3131W_le : ∀ i, (L3131Cert.wq i).toQ ≤ (L3131W i).toQ := rad2W_le _

theorem L3131W_nonneg : ∀ i, 0 ≤ (L3131Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3131Wq i).toQ := by fin_cases i <;> norm_num [L3131Wq, QR.toQ]
  exact h

theorem L3131Shape : L3131Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3131Hlo : ∀ i, ((L3131Lo i).toQ : ℝ) ≤ ((L3131Cq i).toQ : ℝ) := by
  intro i
  have h : (L3131Lo i).toQ ≤ (L3131Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3131Hhi : ∀ i, ((L3131Cq i).toQ : ℝ) ≤ ((L3131Hi i).toQ : ℝ) := by
  intro i
  have h : (L3131Cq i).toQ ≤ (L3131Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3131Hwlo : ∀ i, ((L3131Cq i).toQ : ℝ) - ((L3131Lo i).toQ : ℝ) ≤ ((L3131Wq i).toQ : ℝ) := by
  intro i
  have h : (L3131Cq i).toQ - (L3131Lo i).toQ ≤ (L3131Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3131Hwhi : ∀ i, ((L3131Hi i).toQ : ℝ) - ((L3131Cq i).toQ : ℝ) ≤ ((L3131Wq i).toQ : ℝ) := by
  intro i
  have h : (L3131Hi i).toQ - (L3131Cq i).toQ ≤ (L3131Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3131Ctx : NLCtx L3131Cert :=
  mkCtx L3131Cert L3131Hlo L3131Hhi L3131Hwlo L3131Hwhi

/-- **The packed terminal accepts `L3131`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3131Term : pCheckTerm L3131W L3131Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3131TermPos : ∀ x ∈ L3131Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3131Ctx) L3131W_le L3131W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3131Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3131Shape pshapes_len)
    L3131Shape hpos hfoldPS L3131Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3131Bank {x : Fin 6 → ℝ} (hx : x ∈ L3131Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3131TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3132 -/

def L3132Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3132Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3132Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3132Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3132Cert : NLICert6 := mkRad2Cert L3132Lo L3132Hi L3132Cq L3132Wq

def L3132W : Fin 6 → PInt := rad2W L3132Cert

theorem L3132W_le : ∀ i, (L3132Cert.wq i).toQ ≤ (L3132W i).toQ := rad2W_le _

theorem L3132W_nonneg : ∀ i, 0 ≤ (L3132Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3132Wq i).toQ := by fin_cases i <;> norm_num [L3132Wq, QR.toQ]
  exact h

theorem L3132Shape : L3132Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3132Hlo : ∀ i, ((L3132Lo i).toQ : ℝ) ≤ ((L3132Cq i).toQ : ℝ) := by
  intro i
  have h : (L3132Lo i).toQ ≤ (L3132Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3132Hhi : ∀ i, ((L3132Cq i).toQ : ℝ) ≤ ((L3132Hi i).toQ : ℝ) := by
  intro i
  have h : (L3132Cq i).toQ ≤ (L3132Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3132Hwlo : ∀ i, ((L3132Cq i).toQ : ℝ) - ((L3132Lo i).toQ : ℝ) ≤ ((L3132Wq i).toQ : ℝ) := by
  intro i
  have h : (L3132Cq i).toQ - (L3132Lo i).toQ ≤ (L3132Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3132Hwhi : ∀ i, ((L3132Hi i).toQ : ℝ) - ((L3132Cq i).toQ : ℝ) ≤ ((L3132Wq i).toQ : ℝ) := by
  intro i
  have h : (L3132Hi i).toQ - (L3132Cq i).toQ ≤ (L3132Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3132Ctx : NLCtx L3132Cert :=
  mkCtx L3132Cert L3132Hlo L3132Hhi L3132Hwlo L3132Hwhi

/-- **The packed terminal accepts `L3132`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3132Term : pCheckTerm L3132W L3132Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3132TermPos : ∀ x ∈ L3132Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3132Ctx) L3132W_le L3132W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3132Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3132Shape pshapes_len)
    L3132Shape hpos hfoldPS L3132Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3132Bank {x : Fin 6 → ℝ} (hx : x ∈ L3132Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3132TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3133 -/

def L3133Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3133Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3133Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3133Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3133Cert : NLICert6 := mkRad2Cert L3133Lo L3133Hi L3133Cq L3133Wq

def L3133W : Fin 6 → PInt := rad2W L3133Cert

theorem L3133W_le : ∀ i, (L3133Cert.wq i).toQ ≤ (L3133W i).toQ := rad2W_le _

theorem L3133W_nonneg : ∀ i, 0 ≤ (L3133Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3133Wq i).toQ := by fin_cases i <;> norm_num [L3133Wq, QR.toQ]
  exact h

theorem L3133Shape : L3133Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3133Hlo : ∀ i, ((L3133Lo i).toQ : ℝ) ≤ ((L3133Cq i).toQ : ℝ) := by
  intro i
  have h : (L3133Lo i).toQ ≤ (L3133Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3133Hhi : ∀ i, ((L3133Cq i).toQ : ℝ) ≤ ((L3133Hi i).toQ : ℝ) := by
  intro i
  have h : (L3133Cq i).toQ ≤ (L3133Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3133Hwlo : ∀ i, ((L3133Cq i).toQ : ℝ) - ((L3133Lo i).toQ : ℝ) ≤ ((L3133Wq i).toQ : ℝ) := by
  intro i
  have h : (L3133Cq i).toQ - (L3133Lo i).toQ ≤ (L3133Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3133Hwhi : ∀ i, ((L3133Hi i).toQ : ℝ) - ((L3133Cq i).toQ : ℝ) ≤ ((L3133Wq i).toQ : ℝ) := by
  intro i
  have h : (L3133Hi i).toQ - (L3133Cq i).toQ ≤ (L3133Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3133Ctx : NLCtx L3133Cert :=
  mkCtx L3133Cert L3133Hlo L3133Hhi L3133Hwlo L3133Hwhi

/-- **The packed terminal accepts `L3133`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3133Term : pCheckTerm L3133W L3133Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3133TermPos : ∀ x ∈ L3133Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3133Ctx) L3133W_le L3133W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3133Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3133Shape pshapes_len)
    L3133Shape hpos hfoldPS L3133Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3133Bank {x : Fin 6 → ℝ} (hx : x ∈ L3133Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3133TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3134 -/

def L3134Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3134Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3134Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3134Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3134Cert : NLICert6 := mkRad2Cert L3134Lo L3134Hi L3134Cq L3134Wq

def L3134W : Fin 6 → PInt := rad2W L3134Cert

theorem L3134W_le : ∀ i, (L3134Cert.wq i).toQ ≤ (L3134W i).toQ := rad2W_le _

theorem L3134W_nonneg : ∀ i, 0 ≤ (L3134Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3134Wq i).toQ := by fin_cases i <;> norm_num [L3134Wq, QR.toQ]
  exact h

theorem L3134Shape : L3134Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3134Hlo : ∀ i, ((L3134Lo i).toQ : ℝ) ≤ ((L3134Cq i).toQ : ℝ) := by
  intro i
  have h : (L3134Lo i).toQ ≤ (L3134Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3134Hhi : ∀ i, ((L3134Cq i).toQ : ℝ) ≤ ((L3134Hi i).toQ : ℝ) := by
  intro i
  have h : (L3134Cq i).toQ ≤ (L3134Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3134Hwlo : ∀ i, ((L3134Cq i).toQ : ℝ) - ((L3134Lo i).toQ : ℝ) ≤ ((L3134Wq i).toQ : ℝ) := by
  intro i
  have h : (L3134Cq i).toQ - (L3134Lo i).toQ ≤ (L3134Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3134Hwhi : ∀ i, ((L3134Hi i).toQ : ℝ) - ((L3134Cq i).toQ : ℝ) ≤ ((L3134Wq i).toQ : ℝ) := by
  intro i
  have h : (L3134Hi i).toQ - (L3134Cq i).toQ ≤ (L3134Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3134Ctx : NLCtx L3134Cert :=
  mkCtx L3134Cert L3134Hlo L3134Hhi L3134Hwlo L3134Hwhi

/-- **The packed terminal accepts `L3134`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3134Term : pCheckTerm L3134W L3134Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3134TermPos : ∀ x ∈ L3134Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3134Ctx) L3134W_le L3134W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3134Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3134Shape pshapes_len)
    L3134Shape hpos hfoldPS L3134Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3134Bank {x : Fin 6 → ℝ} (hx : x ∈ L3134Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3134TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3135 -/

def L3135Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3135Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3135Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3135Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3135Cert : NLICert6 := mkRad2Cert L3135Lo L3135Hi L3135Cq L3135Wq

def L3135W : Fin 6 → PInt := rad2W L3135Cert

theorem L3135W_le : ∀ i, (L3135Cert.wq i).toQ ≤ (L3135W i).toQ := rad2W_le _

theorem L3135W_nonneg : ∀ i, 0 ≤ (L3135Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3135Wq i).toQ := by fin_cases i <;> norm_num [L3135Wq, QR.toQ]
  exact h

theorem L3135Shape : L3135Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3135Hlo : ∀ i, ((L3135Lo i).toQ : ℝ) ≤ ((L3135Cq i).toQ : ℝ) := by
  intro i
  have h : (L3135Lo i).toQ ≤ (L3135Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3135Hhi : ∀ i, ((L3135Cq i).toQ : ℝ) ≤ ((L3135Hi i).toQ : ℝ) := by
  intro i
  have h : (L3135Cq i).toQ ≤ (L3135Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3135Hwlo : ∀ i, ((L3135Cq i).toQ : ℝ) - ((L3135Lo i).toQ : ℝ) ≤ ((L3135Wq i).toQ : ℝ) := by
  intro i
  have h : (L3135Cq i).toQ - (L3135Lo i).toQ ≤ (L3135Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3135Hwhi : ∀ i, ((L3135Hi i).toQ : ℝ) - ((L3135Cq i).toQ : ℝ) ≤ ((L3135Wq i).toQ : ℝ) := by
  intro i
  have h : (L3135Hi i).toQ - (L3135Cq i).toQ ≤ (L3135Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3135Ctx : NLCtx L3135Cert :=
  mkCtx L3135Cert L3135Hlo L3135Hhi L3135Hwlo L3135Hwhi

/-- **The packed terminal accepts `L3135`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3135Term : pCheckTerm L3135W L3135Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3135TermPos : ∀ x ∈ L3135Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3135Ctx) L3135W_le L3135W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3135Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3135Shape pshapes_len)
    L3135Shape hpos hfoldPS L3135Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3135Bank {x : Fin 6 → ℝ} (hx : x ∈ L3135Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3135TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
