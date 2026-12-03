/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_225 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3600 -/

def L3600Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3600Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3600Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3600Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3600Cert : NLICert6 := mkRad2Cert L3600Lo L3600Hi L3600Cq L3600Wq

def L3600W : Fin 6 → PInt := rad2W L3600Cert

theorem L3600W_le : ∀ i, (L3600Cert.wq i).toQ ≤ (L3600W i).toQ := rad2W_le _

theorem L3600W_nonneg : ∀ i, 0 ≤ (L3600Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3600Wq i).toQ := by fin_cases i <;> norm_num [L3600Wq, QR.toQ]
  exact h

theorem L3600Shape : L3600Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3600Hlo : ∀ i, ((L3600Lo i).toQ : ℝ) ≤ ((L3600Cq i).toQ : ℝ) := by
  intro i
  have h : (L3600Lo i).toQ ≤ (L3600Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3600Hhi : ∀ i, ((L3600Cq i).toQ : ℝ) ≤ ((L3600Hi i).toQ : ℝ) := by
  intro i
  have h : (L3600Cq i).toQ ≤ (L3600Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3600Hwlo : ∀ i, ((L3600Cq i).toQ : ℝ) - ((L3600Lo i).toQ : ℝ) ≤ ((L3600Wq i).toQ : ℝ) := by
  intro i
  have h : (L3600Cq i).toQ - (L3600Lo i).toQ ≤ (L3600Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3600Hwhi : ∀ i, ((L3600Hi i).toQ : ℝ) - ((L3600Cq i).toQ : ℝ) ≤ ((L3600Wq i).toQ : ℝ) := by
  intro i
  have h : (L3600Hi i).toQ - (L3600Cq i).toQ ≤ (L3600Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3600Ctx : NLCtx L3600Cert :=
  mkCtx L3600Cert L3600Hlo L3600Hhi L3600Hwlo L3600Hwhi

/-- **The packed terminal accepts `L3600`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3600Term : pCheckTerm L3600W L3600Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3600TermPos : ∀ x ∈ L3600Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3600Ctx) L3600W_le L3600W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3600Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3600Shape pshapes_len)
    L3600Shape hpos hfoldPS L3600Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3600Bank {x : Fin 6 → ℝ} (hx : x ∈ L3600Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3600TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3601 -/

def L3601Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3601Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3601Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3601Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3601Cert : NLICert6 := mkRad2Cert L3601Lo L3601Hi L3601Cq L3601Wq

def L3601W : Fin 6 → PInt := rad2W L3601Cert

theorem L3601W_le : ∀ i, (L3601Cert.wq i).toQ ≤ (L3601W i).toQ := rad2W_le _

theorem L3601W_nonneg : ∀ i, 0 ≤ (L3601Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3601Wq i).toQ := by fin_cases i <;> norm_num [L3601Wq, QR.toQ]
  exact h

theorem L3601Shape : L3601Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3601Hlo : ∀ i, ((L3601Lo i).toQ : ℝ) ≤ ((L3601Cq i).toQ : ℝ) := by
  intro i
  have h : (L3601Lo i).toQ ≤ (L3601Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3601Hhi : ∀ i, ((L3601Cq i).toQ : ℝ) ≤ ((L3601Hi i).toQ : ℝ) := by
  intro i
  have h : (L3601Cq i).toQ ≤ (L3601Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3601Hwlo : ∀ i, ((L3601Cq i).toQ : ℝ) - ((L3601Lo i).toQ : ℝ) ≤ ((L3601Wq i).toQ : ℝ) := by
  intro i
  have h : (L3601Cq i).toQ - (L3601Lo i).toQ ≤ (L3601Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3601Hwhi : ∀ i, ((L3601Hi i).toQ : ℝ) - ((L3601Cq i).toQ : ℝ) ≤ ((L3601Wq i).toQ : ℝ) := by
  intro i
  have h : (L3601Hi i).toQ - (L3601Cq i).toQ ≤ (L3601Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3601Ctx : NLCtx L3601Cert :=
  mkCtx L3601Cert L3601Hlo L3601Hhi L3601Hwlo L3601Hwhi

/-- **The packed terminal accepts `L3601`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3601Term : pCheckTerm L3601W L3601Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3601TermPos : ∀ x ∈ L3601Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3601Ctx) L3601W_le L3601W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3601Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3601Shape pshapes_len)
    L3601Shape hpos hfoldPS L3601Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3601Bank {x : Fin 6 → ℝ} (hx : x ∈ L3601Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3601TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3602 -/

def L3602Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3602Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3602Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3602Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3602Cert : NLICert6 := mkRad2Cert L3602Lo L3602Hi L3602Cq L3602Wq

def L3602W : Fin 6 → PInt := rad2W L3602Cert

theorem L3602W_le : ∀ i, (L3602Cert.wq i).toQ ≤ (L3602W i).toQ := rad2W_le _

theorem L3602W_nonneg : ∀ i, 0 ≤ (L3602Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3602Wq i).toQ := by fin_cases i <;> norm_num [L3602Wq, QR.toQ]
  exact h

theorem L3602Shape : L3602Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3602Hlo : ∀ i, ((L3602Lo i).toQ : ℝ) ≤ ((L3602Cq i).toQ : ℝ) := by
  intro i
  have h : (L3602Lo i).toQ ≤ (L3602Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3602Hhi : ∀ i, ((L3602Cq i).toQ : ℝ) ≤ ((L3602Hi i).toQ : ℝ) := by
  intro i
  have h : (L3602Cq i).toQ ≤ (L3602Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3602Hwlo : ∀ i, ((L3602Cq i).toQ : ℝ) - ((L3602Lo i).toQ : ℝ) ≤ ((L3602Wq i).toQ : ℝ) := by
  intro i
  have h : (L3602Cq i).toQ - (L3602Lo i).toQ ≤ (L3602Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3602Hwhi : ∀ i, ((L3602Hi i).toQ : ℝ) - ((L3602Cq i).toQ : ℝ) ≤ ((L3602Wq i).toQ : ℝ) := by
  intro i
  have h : (L3602Hi i).toQ - (L3602Cq i).toQ ≤ (L3602Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3602Ctx : NLCtx L3602Cert :=
  mkCtx L3602Cert L3602Hlo L3602Hhi L3602Hwlo L3602Hwhi

/-- **The packed terminal accepts `L3602`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3602Term : pCheckTerm L3602W L3602Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3602TermPos : ∀ x ∈ L3602Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3602Ctx) L3602W_le L3602W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3602Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3602Shape pshapes_len)
    L3602Shape hpos hfoldPS L3602Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3602Bank {x : Fin 6 → ℝ} (hx : x ∈ L3602Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3602TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3603 -/

def L3603Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3603Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3603Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3603Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3603Cert : NLICert6 := mkRad2Cert L3603Lo L3603Hi L3603Cq L3603Wq

def L3603W : Fin 6 → PInt := rad2W L3603Cert

theorem L3603W_le : ∀ i, (L3603Cert.wq i).toQ ≤ (L3603W i).toQ := rad2W_le _

theorem L3603W_nonneg : ∀ i, 0 ≤ (L3603Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3603Wq i).toQ := by fin_cases i <;> norm_num [L3603Wq, QR.toQ]
  exact h

theorem L3603Shape : L3603Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3603Hlo : ∀ i, ((L3603Lo i).toQ : ℝ) ≤ ((L3603Cq i).toQ : ℝ) := by
  intro i
  have h : (L3603Lo i).toQ ≤ (L3603Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3603Hhi : ∀ i, ((L3603Cq i).toQ : ℝ) ≤ ((L3603Hi i).toQ : ℝ) := by
  intro i
  have h : (L3603Cq i).toQ ≤ (L3603Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3603Hwlo : ∀ i, ((L3603Cq i).toQ : ℝ) - ((L3603Lo i).toQ : ℝ) ≤ ((L3603Wq i).toQ : ℝ) := by
  intro i
  have h : (L3603Cq i).toQ - (L3603Lo i).toQ ≤ (L3603Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3603Hwhi : ∀ i, ((L3603Hi i).toQ : ℝ) - ((L3603Cq i).toQ : ℝ) ≤ ((L3603Wq i).toQ : ℝ) := by
  intro i
  have h : (L3603Hi i).toQ - (L3603Cq i).toQ ≤ (L3603Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3603Ctx : NLCtx L3603Cert :=
  mkCtx L3603Cert L3603Hlo L3603Hhi L3603Hwlo L3603Hwhi

/-- **The packed terminal accepts `L3603`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3603Term : pCheckTerm L3603W L3603Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3603TermPos : ∀ x ∈ L3603Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3603Ctx) L3603W_le L3603W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3603Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3603Shape pshapes_len)
    L3603Shape hpos hfoldPS L3603Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3603Bank {x : Fin 6 → ℝ} (hx : x ∈ L3603Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3603TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3604 -/

def L3604Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3604Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3604Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def L3604Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3604Cert : NLICert6 := mkRad2Cert L3604Lo L3604Hi L3604Cq L3604Wq

def L3604W : Fin 6 → PInt := rad2W L3604Cert

theorem L3604W_le : ∀ i, (L3604Cert.wq i).toQ ≤ (L3604W i).toQ := rad2W_le _

theorem L3604W_nonneg : ∀ i, 0 ≤ (L3604Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3604Wq i).toQ := by fin_cases i <;> norm_num [L3604Wq, QR.toQ]
  exact h

theorem L3604Shape : L3604Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3604Hlo : ∀ i, ((L3604Lo i).toQ : ℝ) ≤ ((L3604Cq i).toQ : ℝ) := by
  intro i
  have h : (L3604Lo i).toQ ≤ (L3604Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3604Hhi : ∀ i, ((L3604Cq i).toQ : ℝ) ≤ ((L3604Hi i).toQ : ℝ) := by
  intro i
  have h : (L3604Cq i).toQ ≤ (L3604Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3604Hwlo : ∀ i, ((L3604Cq i).toQ : ℝ) - ((L3604Lo i).toQ : ℝ) ≤ ((L3604Wq i).toQ : ℝ) := by
  intro i
  have h : (L3604Cq i).toQ - (L3604Lo i).toQ ≤ (L3604Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3604Hwhi : ∀ i, ((L3604Hi i).toQ : ℝ) - ((L3604Cq i).toQ : ℝ) ≤ ((L3604Wq i).toQ : ℝ) := by
  intro i
  have h : (L3604Hi i).toQ - (L3604Cq i).toQ ≤ (L3604Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3604Ctx : NLCtx L3604Cert :=
  mkCtx L3604Cert L3604Hlo L3604Hhi L3604Hwlo L3604Hwhi

/-- **The packed terminal accepts `L3604`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3604Term : pCheckTerm L3604W L3604Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3604TermPos : ∀ x ∈ L3604Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3604Ctx) L3604W_le L3604W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3604Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3604Shape pshapes_len)
    L3604Shape hpos hfoldPS L3604Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3604Bank {x : Fin 6 → ℝ} (hx : x ∈ L3604Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3604TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3605 -/

def L3605Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3605Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3605Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def L3605Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3605Cert : NLICert6 := mkRad2Cert L3605Lo L3605Hi L3605Cq L3605Wq

def L3605W : Fin 6 → PInt := rad2W L3605Cert

theorem L3605W_le : ∀ i, (L3605Cert.wq i).toQ ≤ (L3605W i).toQ := rad2W_le _

theorem L3605W_nonneg : ∀ i, 0 ≤ (L3605Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3605Wq i).toQ := by fin_cases i <;> norm_num [L3605Wq, QR.toQ]
  exact h

theorem L3605Shape : L3605Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3605Hlo : ∀ i, ((L3605Lo i).toQ : ℝ) ≤ ((L3605Cq i).toQ : ℝ) := by
  intro i
  have h : (L3605Lo i).toQ ≤ (L3605Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3605Hhi : ∀ i, ((L3605Cq i).toQ : ℝ) ≤ ((L3605Hi i).toQ : ℝ) := by
  intro i
  have h : (L3605Cq i).toQ ≤ (L3605Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3605Hwlo : ∀ i, ((L3605Cq i).toQ : ℝ) - ((L3605Lo i).toQ : ℝ) ≤ ((L3605Wq i).toQ : ℝ) := by
  intro i
  have h : (L3605Cq i).toQ - (L3605Lo i).toQ ≤ (L3605Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3605Hwhi : ∀ i, ((L3605Hi i).toQ : ℝ) - ((L3605Cq i).toQ : ℝ) ≤ ((L3605Wq i).toQ : ℝ) := by
  intro i
  have h : (L3605Hi i).toQ - (L3605Cq i).toQ ≤ (L3605Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3605Ctx : NLCtx L3605Cert :=
  mkCtx L3605Cert L3605Hlo L3605Hhi L3605Hwlo L3605Hwhi

/-- **The packed terminal accepts `L3605`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3605Term : pCheckTerm L3605W L3605Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3605TermPos : ∀ x ∈ L3605Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3605Ctx) L3605W_le L3605W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3605Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3605Shape pshapes_len)
    L3605Shape hpos hfoldPS L3605Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3605Bank {x : Fin 6 → ℝ} (hx : x ∈ L3605Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3605TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3606 -/

def L3606Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3606Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3606Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3606Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3606Cert : NLICert6 := mkRad2Cert L3606Lo L3606Hi L3606Cq L3606Wq

def L3606W : Fin 6 → PInt := rad2W L3606Cert

theorem L3606W_le : ∀ i, (L3606Cert.wq i).toQ ≤ (L3606W i).toQ := rad2W_le _

theorem L3606W_nonneg : ∀ i, 0 ≤ (L3606Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3606Wq i).toQ := by fin_cases i <;> norm_num [L3606Wq, QR.toQ]
  exact h

theorem L3606Shape : L3606Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3606Hlo : ∀ i, ((L3606Lo i).toQ : ℝ) ≤ ((L3606Cq i).toQ : ℝ) := by
  intro i
  have h : (L3606Lo i).toQ ≤ (L3606Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3606Hhi : ∀ i, ((L3606Cq i).toQ : ℝ) ≤ ((L3606Hi i).toQ : ℝ) := by
  intro i
  have h : (L3606Cq i).toQ ≤ (L3606Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3606Hwlo : ∀ i, ((L3606Cq i).toQ : ℝ) - ((L3606Lo i).toQ : ℝ) ≤ ((L3606Wq i).toQ : ℝ) := by
  intro i
  have h : (L3606Cq i).toQ - (L3606Lo i).toQ ≤ (L3606Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3606Hwhi : ∀ i, ((L3606Hi i).toQ : ℝ) - ((L3606Cq i).toQ : ℝ) ≤ ((L3606Wq i).toQ : ℝ) := by
  intro i
  have h : (L3606Hi i).toQ - (L3606Cq i).toQ ≤ (L3606Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3606Ctx : NLCtx L3606Cert :=
  mkCtx L3606Cert L3606Hlo L3606Hhi L3606Hwlo L3606Hwhi

/-- **The packed terminal accepts `L3606`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3606Term : pCheckTerm L3606W L3606Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3606TermPos : ∀ x ∈ L3606Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3606Ctx) L3606W_le L3606W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3606Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3606Shape pshapes_len)
    L3606Shape hpos hfoldPS L3606Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3606Bank {x : Fin 6 → ℝ} (hx : x ∈ L3606Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3606TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3607 -/

def L3607Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3607Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3607Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3607Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3607Cert : NLICert6 := mkRad2Cert L3607Lo L3607Hi L3607Cq L3607Wq

def L3607W : Fin 6 → PInt := rad2W L3607Cert

theorem L3607W_le : ∀ i, (L3607Cert.wq i).toQ ≤ (L3607W i).toQ := rad2W_le _

theorem L3607W_nonneg : ∀ i, 0 ≤ (L3607Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3607Wq i).toQ := by fin_cases i <;> norm_num [L3607Wq, QR.toQ]
  exact h

theorem L3607Shape : L3607Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3607Hlo : ∀ i, ((L3607Lo i).toQ : ℝ) ≤ ((L3607Cq i).toQ : ℝ) := by
  intro i
  have h : (L3607Lo i).toQ ≤ (L3607Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3607Hhi : ∀ i, ((L3607Cq i).toQ : ℝ) ≤ ((L3607Hi i).toQ : ℝ) := by
  intro i
  have h : (L3607Cq i).toQ ≤ (L3607Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3607Hwlo : ∀ i, ((L3607Cq i).toQ : ℝ) - ((L3607Lo i).toQ : ℝ) ≤ ((L3607Wq i).toQ : ℝ) := by
  intro i
  have h : (L3607Cq i).toQ - (L3607Lo i).toQ ≤ (L3607Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3607Hwhi : ∀ i, ((L3607Hi i).toQ : ℝ) - ((L3607Cq i).toQ : ℝ) ≤ ((L3607Wq i).toQ : ℝ) := by
  intro i
  have h : (L3607Hi i).toQ - (L3607Cq i).toQ ≤ (L3607Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3607Ctx : NLCtx L3607Cert :=
  mkCtx L3607Cert L3607Hlo L3607Hhi L3607Hwlo L3607Hwhi

/-- **The packed terminal accepts `L3607`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3607Term : pCheckTerm L3607W L3607Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3607TermPos : ∀ x ∈ L3607Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3607Ctx) L3607W_le L3607W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3607Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3607Shape pshapes_len)
    L3607Shape hpos hfoldPS L3607Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3607Bank {x : Fin 6 → ℝ} (hx : x ∈ L3607Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3607TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3608 -/

def L3608Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3608Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3608Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3608Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3608Cert : NLICert6 := mkRad2Cert L3608Lo L3608Hi L3608Cq L3608Wq

def L3608W : Fin 6 → PInt := rad2W L3608Cert

theorem L3608W_le : ∀ i, (L3608Cert.wq i).toQ ≤ (L3608W i).toQ := rad2W_le _

theorem L3608W_nonneg : ∀ i, 0 ≤ (L3608Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3608Wq i).toQ := by fin_cases i <;> norm_num [L3608Wq, QR.toQ]
  exact h

theorem L3608Shape : L3608Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3608Hlo : ∀ i, ((L3608Lo i).toQ : ℝ) ≤ ((L3608Cq i).toQ : ℝ) := by
  intro i
  have h : (L3608Lo i).toQ ≤ (L3608Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3608Hhi : ∀ i, ((L3608Cq i).toQ : ℝ) ≤ ((L3608Hi i).toQ : ℝ) := by
  intro i
  have h : (L3608Cq i).toQ ≤ (L3608Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3608Hwlo : ∀ i, ((L3608Cq i).toQ : ℝ) - ((L3608Lo i).toQ : ℝ) ≤ ((L3608Wq i).toQ : ℝ) := by
  intro i
  have h : (L3608Cq i).toQ - (L3608Lo i).toQ ≤ (L3608Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3608Hwhi : ∀ i, ((L3608Hi i).toQ : ℝ) - ((L3608Cq i).toQ : ℝ) ≤ ((L3608Wq i).toQ : ℝ) := by
  intro i
  have h : (L3608Hi i).toQ - (L3608Cq i).toQ ≤ (L3608Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3608Ctx : NLCtx L3608Cert :=
  mkCtx L3608Cert L3608Hlo L3608Hhi L3608Hwlo L3608Hwhi

/-- **The packed terminal accepts `L3608`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3608Term : pCheckTerm L3608W L3608Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3608TermPos : ∀ x ∈ L3608Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3608Ctx) L3608W_le L3608W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3608Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3608Shape pshapes_len)
    L3608Shape hpos hfoldPS L3608Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3608Bank {x : Fin 6 → ℝ} (hx : x ∈ L3608Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3608TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3609 -/

def L3609Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3609Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3609Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3609Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3609Cert : NLICert6 := mkRad2Cert L3609Lo L3609Hi L3609Cq L3609Wq

def L3609W : Fin 6 → PInt := rad2W L3609Cert

theorem L3609W_le : ∀ i, (L3609Cert.wq i).toQ ≤ (L3609W i).toQ := rad2W_le _

theorem L3609W_nonneg : ∀ i, 0 ≤ (L3609Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3609Wq i).toQ := by fin_cases i <;> norm_num [L3609Wq, QR.toQ]
  exact h

theorem L3609Shape : L3609Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3609Hlo : ∀ i, ((L3609Lo i).toQ : ℝ) ≤ ((L3609Cq i).toQ : ℝ) := by
  intro i
  have h : (L3609Lo i).toQ ≤ (L3609Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3609Hhi : ∀ i, ((L3609Cq i).toQ : ℝ) ≤ ((L3609Hi i).toQ : ℝ) := by
  intro i
  have h : (L3609Cq i).toQ ≤ (L3609Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3609Hwlo : ∀ i, ((L3609Cq i).toQ : ℝ) - ((L3609Lo i).toQ : ℝ) ≤ ((L3609Wq i).toQ : ℝ) := by
  intro i
  have h : (L3609Cq i).toQ - (L3609Lo i).toQ ≤ (L3609Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3609Hwhi : ∀ i, ((L3609Hi i).toQ : ℝ) - ((L3609Cq i).toQ : ℝ) ≤ ((L3609Wq i).toQ : ℝ) := by
  intro i
  have h : (L3609Hi i).toQ - (L3609Cq i).toQ ≤ (L3609Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3609Ctx : NLCtx L3609Cert :=
  mkCtx L3609Cert L3609Hlo L3609Hhi L3609Hwlo L3609Hwhi

/-- **The packed terminal accepts `L3609`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3609Term : pCheckTerm L3609W L3609Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3609TermPos : ∀ x ∈ L3609Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3609Ctx) L3609W_le L3609W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3609Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3609Shape pshapes_len)
    L3609Shape hpos hfoldPS L3609Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3609Bank {x : Fin 6 → ℝ} (hx : x ∈ L3609Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3609TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3610 -/

def L3610Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3610Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3610Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3610Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3610Cert : NLICert6 := mkRad2Cert L3610Lo L3610Hi L3610Cq L3610Wq

def L3610W : Fin 6 → PInt := rad2W L3610Cert

theorem L3610W_le : ∀ i, (L3610Cert.wq i).toQ ≤ (L3610W i).toQ := rad2W_le _

theorem L3610W_nonneg : ∀ i, 0 ≤ (L3610Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3610Wq i).toQ := by fin_cases i <;> norm_num [L3610Wq, QR.toQ]
  exact h

theorem L3610Shape : L3610Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3610Hlo : ∀ i, ((L3610Lo i).toQ : ℝ) ≤ ((L3610Cq i).toQ : ℝ) := by
  intro i
  have h : (L3610Lo i).toQ ≤ (L3610Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3610Hhi : ∀ i, ((L3610Cq i).toQ : ℝ) ≤ ((L3610Hi i).toQ : ℝ) := by
  intro i
  have h : (L3610Cq i).toQ ≤ (L3610Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3610Hwlo : ∀ i, ((L3610Cq i).toQ : ℝ) - ((L3610Lo i).toQ : ℝ) ≤ ((L3610Wq i).toQ : ℝ) := by
  intro i
  have h : (L3610Cq i).toQ - (L3610Lo i).toQ ≤ (L3610Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3610Hwhi : ∀ i, ((L3610Hi i).toQ : ℝ) - ((L3610Cq i).toQ : ℝ) ≤ ((L3610Wq i).toQ : ℝ) := by
  intro i
  have h : (L3610Hi i).toQ - (L3610Cq i).toQ ≤ (L3610Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3610Ctx : NLCtx L3610Cert :=
  mkCtx L3610Cert L3610Hlo L3610Hhi L3610Hwlo L3610Hwhi

/-- **The packed terminal accepts `L3610`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3610Term : pCheckTerm L3610W L3610Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3610TermPos : ∀ x ∈ L3610Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3610Ctx) L3610W_le L3610W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3610Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3610Shape pshapes_len)
    L3610Shape hpos hfoldPS L3610Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3610Bank {x : Fin 6 → ℝ} (hx : x ∈ L3610Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3610TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3611 -/

def L3611Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3611Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3611Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3611Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3611Cert : NLICert6 := mkRad2Cert L3611Lo L3611Hi L3611Cq L3611Wq

def L3611W : Fin 6 → PInt := rad2W L3611Cert

theorem L3611W_le : ∀ i, (L3611Cert.wq i).toQ ≤ (L3611W i).toQ := rad2W_le _

theorem L3611W_nonneg : ∀ i, 0 ≤ (L3611Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3611Wq i).toQ := by fin_cases i <;> norm_num [L3611Wq, QR.toQ]
  exact h

theorem L3611Shape : L3611Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3611Hlo : ∀ i, ((L3611Lo i).toQ : ℝ) ≤ ((L3611Cq i).toQ : ℝ) := by
  intro i
  have h : (L3611Lo i).toQ ≤ (L3611Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3611Hhi : ∀ i, ((L3611Cq i).toQ : ℝ) ≤ ((L3611Hi i).toQ : ℝ) := by
  intro i
  have h : (L3611Cq i).toQ ≤ (L3611Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3611Hwlo : ∀ i, ((L3611Cq i).toQ : ℝ) - ((L3611Lo i).toQ : ℝ) ≤ ((L3611Wq i).toQ : ℝ) := by
  intro i
  have h : (L3611Cq i).toQ - (L3611Lo i).toQ ≤ (L3611Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3611Hwhi : ∀ i, ((L3611Hi i).toQ : ℝ) - ((L3611Cq i).toQ : ℝ) ≤ ((L3611Wq i).toQ : ℝ) := by
  intro i
  have h : (L3611Hi i).toQ - (L3611Cq i).toQ ≤ (L3611Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3611Ctx : NLCtx L3611Cert :=
  mkCtx L3611Cert L3611Hlo L3611Hhi L3611Hwlo L3611Hwhi

/-- **The packed terminal accepts `L3611`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3611Term : pCheckTerm L3611W L3611Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3611TermPos : ∀ x ∈ L3611Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3611Ctx) L3611W_le L3611W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3611Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3611Shape pshapes_len)
    L3611Shape hpos hfoldPS L3611Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3611Bank {x : Fin 6 → ℝ} (hx : x ∈ L3611Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3611TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3612 -/

def L3612Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3612Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3612Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3612Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3612Cert : NLICert6 := mkRad2Cert L3612Lo L3612Hi L3612Cq L3612Wq

def L3612W : Fin 6 → PInt := rad2W L3612Cert

theorem L3612W_le : ∀ i, (L3612Cert.wq i).toQ ≤ (L3612W i).toQ := rad2W_le _

theorem L3612W_nonneg : ∀ i, 0 ≤ (L3612Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3612Wq i).toQ := by fin_cases i <;> norm_num [L3612Wq, QR.toQ]
  exact h

theorem L3612Shape : L3612Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3612Hlo : ∀ i, ((L3612Lo i).toQ : ℝ) ≤ ((L3612Cq i).toQ : ℝ) := by
  intro i
  have h : (L3612Lo i).toQ ≤ (L3612Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3612Hhi : ∀ i, ((L3612Cq i).toQ : ℝ) ≤ ((L3612Hi i).toQ : ℝ) := by
  intro i
  have h : (L3612Cq i).toQ ≤ (L3612Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3612Hwlo : ∀ i, ((L3612Cq i).toQ : ℝ) - ((L3612Lo i).toQ : ℝ) ≤ ((L3612Wq i).toQ : ℝ) := by
  intro i
  have h : (L3612Cq i).toQ - (L3612Lo i).toQ ≤ (L3612Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3612Hwhi : ∀ i, ((L3612Hi i).toQ : ℝ) - ((L3612Cq i).toQ : ℝ) ≤ ((L3612Wq i).toQ : ℝ) := by
  intro i
  have h : (L3612Hi i).toQ - (L3612Cq i).toQ ≤ (L3612Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3612Ctx : NLCtx L3612Cert :=
  mkCtx L3612Cert L3612Hlo L3612Hhi L3612Hwlo L3612Hwhi

/-- **The packed terminal accepts `L3612`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3612Term : pCheckTerm L3612W L3612Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3612TermPos : ∀ x ∈ L3612Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3612Ctx) L3612W_le L3612W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3612Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3612Shape pshapes_len)
    L3612Shape hpos hfoldPS L3612Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3612Bank {x : Fin 6 → ℝ} (hx : x ∈ L3612Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3612TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3613 -/

def L3613Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3613Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3613Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3613Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3613Cert : NLICert6 := mkRad2Cert L3613Lo L3613Hi L3613Cq L3613Wq

def L3613W : Fin 6 → PInt := rad2W L3613Cert

theorem L3613W_le : ∀ i, (L3613Cert.wq i).toQ ≤ (L3613W i).toQ := rad2W_le _

theorem L3613W_nonneg : ∀ i, 0 ≤ (L3613Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3613Wq i).toQ := by fin_cases i <;> norm_num [L3613Wq, QR.toQ]
  exact h

theorem L3613Shape : L3613Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3613Hlo : ∀ i, ((L3613Lo i).toQ : ℝ) ≤ ((L3613Cq i).toQ : ℝ) := by
  intro i
  have h : (L3613Lo i).toQ ≤ (L3613Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3613Hhi : ∀ i, ((L3613Cq i).toQ : ℝ) ≤ ((L3613Hi i).toQ : ℝ) := by
  intro i
  have h : (L3613Cq i).toQ ≤ (L3613Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3613Hwlo : ∀ i, ((L3613Cq i).toQ : ℝ) - ((L3613Lo i).toQ : ℝ) ≤ ((L3613Wq i).toQ : ℝ) := by
  intro i
  have h : (L3613Cq i).toQ - (L3613Lo i).toQ ≤ (L3613Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3613Hwhi : ∀ i, ((L3613Hi i).toQ : ℝ) - ((L3613Cq i).toQ : ℝ) ≤ ((L3613Wq i).toQ : ℝ) := by
  intro i
  have h : (L3613Hi i).toQ - (L3613Cq i).toQ ≤ (L3613Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3613Ctx : NLCtx L3613Cert :=
  mkCtx L3613Cert L3613Hlo L3613Hhi L3613Hwlo L3613Hwhi

/-- **The packed terminal accepts `L3613`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3613Term : pCheckTerm L3613W L3613Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3613TermPos : ∀ x ∈ L3613Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3613Ctx) L3613W_le L3613W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3613Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3613Shape pshapes_len)
    L3613Shape hpos hfoldPS L3613Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3613Bank {x : Fin 6 → ℝ} (hx : x ∈ L3613Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3613TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3614 -/

def L3614Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3614Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3614Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3614Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3614Cert : NLICert6 := mkRad2Cert L3614Lo L3614Hi L3614Cq L3614Wq

def L3614W : Fin 6 → PInt := rad2W L3614Cert

theorem L3614W_le : ∀ i, (L3614Cert.wq i).toQ ≤ (L3614W i).toQ := rad2W_le _

theorem L3614W_nonneg : ∀ i, 0 ≤ (L3614Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3614Wq i).toQ := by fin_cases i <;> norm_num [L3614Wq, QR.toQ]
  exact h

theorem L3614Shape : L3614Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3614Hlo : ∀ i, ((L3614Lo i).toQ : ℝ) ≤ ((L3614Cq i).toQ : ℝ) := by
  intro i
  have h : (L3614Lo i).toQ ≤ (L3614Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3614Hhi : ∀ i, ((L3614Cq i).toQ : ℝ) ≤ ((L3614Hi i).toQ : ℝ) := by
  intro i
  have h : (L3614Cq i).toQ ≤ (L3614Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3614Hwlo : ∀ i, ((L3614Cq i).toQ : ℝ) - ((L3614Lo i).toQ : ℝ) ≤ ((L3614Wq i).toQ : ℝ) := by
  intro i
  have h : (L3614Cq i).toQ - (L3614Lo i).toQ ≤ (L3614Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3614Hwhi : ∀ i, ((L3614Hi i).toQ : ℝ) - ((L3614Cq i).toQ : ℝ) ≤ ((L3614Wq i).toQ : ℝ) := by
  intro i
  have h : (L3614Hi i).toQ - (L3614Cq i).toQ ≤ (L3614Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3614Ctx : NLCtx L3614Cert :=
  mkCtx L3614Cert L3614Hlo L3614Hhi L3614Hwlo L3614Hwhi

/-- **The packed terminal accepts `L3614`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3614Term : pCheckTerm L3614W L3614Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3614TermPos : ∀ x ∈ L3614Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3614Ctx) L3614W_le L3614W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3614Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3614Shape pshapes_len)
    L3614Shape hpos hfoldPS L3614Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3614Bank {x : Fin 6 → ℝ} (hx : x ∈ L3614Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3614TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3615 -/

def L3615Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3615Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3615Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3615Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3615Cert : NLICert6 := mkRad2Cert L3615Lo L3615Hi L3615Cq L3615Wq

def L3615W : Fin 6 → PInt := rad2W L3615Cert

theorem L3615W_le : ∀ i, (L3615Cert.wq i).toQ ≤ (L3615W i).toQ := rad2W_le _

theorem L3615W_nonneg : ∀ i, 0 ≤ (L3615Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3615Wq i).toQ := by fin_cases i <;> norm_num [L3615Wq, QR.toQ]
  exact h

theorem L3615Shape : L3615Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3615Hlo : ∀ i, ((L3615Lo i).toQ : ℝ) ≤ ((L3615Cq i).toQ : ℝ) := by
  intro i
  have h : (L3615Lo i).toQ ≤ (L3615Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3615Hhi : ∀ i, ((L3615Cq i).toQ : ℝ) ≤ ((L3615Hi i).toQ : ℝ) := by
  intro i
  have h : (L3615Cq i).toQ ≤ (L3615Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3615Hwlo : ∀ i, ((L3615Cq i).toQ : ℝ) - ((L3615Lo i).toQ : ℝ) ≤ ((L3615Wq i).toQ : ℝ) := by
  intro i
  have h : (L3615Cq i).toQ - (L3615Lo i).toQ ≤ (L3615Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3615Hwhi : ∀ i, ((L3615Hi i).toQ : ℝ) - ((L3615Cq i).toQ : ℝ) ≤ ((L3615Wq i).toQ : ℝ) := by
  intro i
  have h : (L3615Hi i).toQ - (L3615Cq i).toQ ≤ (L3615Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3615Ctx : NLCtx L3615Cert :=
  mkCtx L3615Cert L3615Hlo L3615Hhi L3615Hwlo L3615Hwhi

/-- **The packed terminal accepts `L3615`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3615Term : pCheckTerm L3615W L3615Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3615TermPos : ∀ x ∈ L3615Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3615Ctx) L3615W_le L3615W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3615Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3615Shape pshapes_len)
    L3615Shape hpos hfoldPS L3615Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3615Bank {x : Fin 6 → ℝ} (hx : x ∈ L3615Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3615TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
