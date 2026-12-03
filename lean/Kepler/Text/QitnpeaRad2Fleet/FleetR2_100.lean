/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_100 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1600 -/

def L1600Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1600Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1600Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1600Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1600Cert : NLICert6 := mkRad2Cert L1600Lo L1600Hi L1600Cq L1600Wq

def L1600W : Fin 6 → PInt := rad2W L1600Cert

theorem L1600W_le : ∀ i, (L1600Cert.wq i).toQ ≤ (L1600W i).toQ := rad2W_le _

theorem L1600W_nonneg : ∀ i, 0 ≤ (L1600Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1600Wq i).toQ := by fin_cases i <;> norm_num [L1600Wq, QR.toQ]
  exact h

theorem L1600Shape : L1600Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1600Hlo : ∀ i, ((L1600Lo i).toQ : ℝ) ≤ ((L1600Cq i).toQ : ℝ) := by
  intro i
  have h : (L1600Lo i).toQ ≤ (L1600Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1600Hhi : ∀ i, ((L1600Cq i).toQ : ℝ) ≤ ((L1600Hi i).toQ : ℝ) := by
  intro i
  have h : (L1600Cq i).toQ ≤ (L1600Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1600Hwlo : ∀ i, ((L1600Cq i).toQ : ℝ) - ((L1600Lo i).toQ : ℝ) ≤ ((L1600Wq i).toQ : ℝ) := by
  intro i
  have h : (L1600Cq i).toQ - (L1600Lo i).toQ ≤ (L1600Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1600Hwhi : ∀ i, ((L1600Hi i).toQ : ℝ) - ((L1600Cq i).toQ : ℝ) ≤ ((L1600Wq i).toQ : ℝ) := by
  intro i
  have h : (L1600Hi i).toQ - (L1600Cq i).toQ ≤ (L1600Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1600Ctx : NLCtx L1600Cert :=
  mkCtx L1600Cert L1600Hlo L1600Hhi L1600Hwlo L1600Hwhi

/-- **The packed terminal accepts `L1600`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1600Term : pCheckTerm L1600W L1600Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1600TermPos : ∀ x ∈ L1600Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1600Ctx) L1600W_le L1600W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1600Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1600Shape pshapes_len)
    L1600Shape hpos hfoldPS L1600Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1600Bank {x : Fin 6 → ℝ} (hx : x ∈ L1600Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1600TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1601 -/

def L1601Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1601Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1601Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1601Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1601Cert : NLICert6 := mkRad2Cert L1601Lo L1601Hi L1601Cq L1601Wq

def L1601W : Fin 6 → PInt := rad2W L1601Cert

theorem L1601W_le : ∀ i, (L1601Cert.wq i).toQ ≤ (L1601W i).toQ := rad2W_le _

theorem L1601W_nonneg : ∀ i, 0 ≤ (L1601Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1601Wq i).toQ := by fin_cases i <;> norm_num [L1601Wq, QR.toQ]
  exact h

theorem L1601Shape : L1601Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1601Hlo : ∀ i, ((L1601Lo i).toQ : ℝ) ≤ ((L1601Cq i).toQ : ℝ) := by
  intro i
  have h : (L1601Lo i).toQ ≤ (L1601Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1601Hhi : ∀ i, ((L1601Cq i).toQ : ℝ) ≤ ((L1601Hi i).toQ : ℝ) := by
  intro i
  have h : (L1601Cq i).toQ ≤ (L1601Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1601Hwlo : ∀ i, ((L1601Cq i).toQ : ℝ) - ((L1601Lo i).toQ : ℝ) ≤ ((L1601Wq i).toQ : ℝ) := by
  intro i
  have h : (L1601Cq i).toQ - (L1601Lo i).toQ ≤ (L1601Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1601Hwhi : ∀ i, ((L1601Hi i).toQ : ℝ) - ((L1601Cq i).toQ : ℝ) ≤ ((L1601Wq i).toQ : ℝ) := by
  intro i
  have h : (L1601Hi i).toQ - (L1601Cq i).toQ ≤ (L1601Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1601Ctx : NLCtx L1601Cert :=
  mkCtx L1601Cert L1601Hlo L1601Hhi L1601Hwlo L1601Hwhi

/-- **The packed terminal accepts `L1601`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1601Term : pCheckTerm L1601W L1601Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1601TermPos : ∀ x ∈ L1601Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1601Ctx) L1601W_le L1601W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1601Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1601Shape pshapes_len)
    L1601Shape hpos hfoldPS L1601Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1601Bank {x : Fin 6 → ℝ} (hx : x ∈ L1601Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1601TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1602 -/

def L1602Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1602Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1602Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1602Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1602Cert : NLICert6 := mkRad2Cert L1602Lo L1602Hi L1602Cq L1602Wq

def L1602W : Fin 6 → PInt := rad2W L1602Cert

theorem L1602W_le : ∀ i, (L1602Cert.wq i).toQ ≤ (L1602W i).toQ := rad2W_le _

theorem L1602W_nonneg : ∀ i, 0 ≤ (L1602Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1602Wq i).toQ := by fin_cases i <;> norm_num [L1602Wq, QR.toQ]
  exact h

theorem L1602Shape : L1602Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1602Hlo : ∀ i, ((L1602Lo i).toQ : ℝ) ≤ ((L1602Cq i).toQ : ℝ) := by
  intro i
  have h : (L1602Lo i).toQ ≤ (L1602Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1602Hhi : ∀ i, ((L1602Cq i).toQ : ℝ) ≤ ((L1602Hi i).toQ : ℝ) := by
  intro i
  have h : (L1602Cq i).toQ ≤ (L1602Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1602Hwlo : ∀ i, ((L1602Cq i).toQ : ℝ) - ((L1602Lo i).toQ : ℝ) ≤ ((L1602Wq i).toQ : ℝ) := by
  intro i
  have h : (L1602Cq i).toQ - (L1602Lo i).toQ ≤ (L1602Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1602Hwhi : ∀ i, ((L1602Hi i).toQ : ℝ) - ((L1602Cq i).toQ : ℝ) ≤ ((L1602Wq i).toQ : ℝ) := by
  intro i
  have h : (L1602Hi i).toQ - (L1602Cq i).toQ ≤ (L1602Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1602Ctx : NLCtx L1602Cert :=
  mkCtx L1602Cert L1602Hlo L1602Hhi L1602Hwlo L1602Hwhi

/-- **The packed terminal accepts `L1602`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1602Term : pCheckTerm L1602W L1602Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1602TermPos : ∀ x ∈ L1602Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1602Ctx) L1602W_le L1602W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1602Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1602Shape pshapes_len)
    L1602Shape hpos hfoldPS L1602Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1602Bank {x : Fin 6 → ℝ} (hx : x ∈ L1602Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1602TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1603 -/

def L1603Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1603Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1603Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1603Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1603Cert : NLICert6 := mkRad2Cert L1603Lo L1603Hi L1603Cq L1603Wq

def L1603W : Fin 6 → PInt := rad2W L1603Cert

theorem L1603W_le : ∀ i, (L1603Cert.wq i).toQ ≤ (L1603W i).toQ := rad2W_le _

theorem L1603W_nonneg : ∀ i, 0 ≤ (L1603Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1603Wq i).toQ := by fin_cases i <;> norm_num [L1603Wq, QR.toQ]
  exact h

theorem L1603Shape : L1603Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1603Hlo : ∀ i, ((L1603Lo i).toQ : ℝ) ≤ ((L1603Cq i).toQ : ℝ) := by
  intro i
  have h : (L1603Lo i).toQ ≤ (L1603Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1603Hhi : ∀ i, ((L1603Cq i).toQ : ℝ) ≤ ((L1603Hi i).toQ : ℝ) := by
  intro i
  have h : (L1603Cq i).toQ ≤ (L1603Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1603Hwlo : ∀ i, ((L1603Cq i).toQ : ℝ) - ((L1603Lo i).toQ : ℝ) ≤ ((L1603Wq i).toQ : ℝ) := by
  intro i
  have h : (L1603Cq i).toQ - (L1603Lo i).toQ ≤ (L1603Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1603Hwhi : ∀ i, ((L1603Hi i).toQ : ℝ) - ((L1603Cq i).toQ : ℝ) ≤ ((L1603Wq i).toQ : ℝ) := by
  intro i
  have h : (L1603Hi i).toQ - (L1603Cq i).toQ ≤ (L1603Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1603Ctx : NLCtx L1603Cert :=
  mkCtx L1603Cert L1603Hlo L1603Hhi L1603Hwlo L1603Hwhi

/-- **The packed terminal accepts `L1603`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1603Term : pCheckTerm L1603W L1603Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1603TermPos : ∀ x ∈ L1603Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1603Ctx) L1603W_le L1603W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1603Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1603Shape pshapes_len)
    L1603Shape hpos hfoldPS L1603Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1603Bank {x : Fin 6 → ℝ} (hx : x ∈ L1603Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1603TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1604 -/

def L1604Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1604Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1604Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1604Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1604Cert : NLICert6 := mkRad2Cert L1604Lo L1604Hi L1604Cq L1604Wq

def L1604W : Fin 6 → PInt := rad2W L1604Cert

theorem L1604W_le : ∀ i, (L1604Cert.wq i).toQ ≤ (L1604W i).toQ := rad2W_le _

theorem L1604W_nonneg : ∀ i, 0 ≤ (L1604Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1604Wq i).toQ := by fin_cases i <;> norm_num [L1604Wq, QR.toQ]
  exact h

theorem L1604Shape : L1604Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1604Hlo : ∀ i, ((L1604Lo i).toQ : ℝ) ≤ ((L1604Cq i).toQ : ℝ) := by
  intro i
  have h : (L1604Lo i).toQ ≤ (L1604Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1604Hhi : ∀ i, ((L1604Cq i).toQ : ℝ) ≤ ((L1604Hi i).toQ : ℝ) := by
  intro i
  have h : (L1604Cq i).toQ ≤ (L1604Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1604Hwlo : ∀ i, ((L1604Cq i).toQ : ℝ) - ((L1604Lo i).toQ : ℝ) ≤ ((L1604Wq i).toQ : ℝ) := by
  intro i
  have h : (L1604Cq i).toQ - (L1604Lo i).toQ ≤ (L1604Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1604Hwhi : ∀ i, ((L1604Hi i).toQ : ℝ) - ((L1604Cq i).toQ : ℝ) ≤ ((L1604Wq i).toQ : ℝ) := by
  intro i
  have h : (L1604Hi i).toQ - (L1604Cq i).toQ ≤ (L1604Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1604Ctx : NLCtx L1604Cert :=
  mkCtx L1604Cert L1604Hlo L1604Hhi L1604Hwlo L1604Hwhi

/-- **The packed terminal accepts `L1604`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1604Term : pCheckTerm L1604W L1604Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1604TermPos : ∀ x ∈ L1604Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1604Ctx) L1604W_le L1604W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1604Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1604Shape pshapes_len)
    L1604Shape hpos hfoldPS L1604Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1604Bank {x : Fin 6 → ℝ} (hx : x ∈ L1604Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1604TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1605 -/

def L1605Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1605Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1605Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1605Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1605Cert : NLICert6 := mkRad2Cert L1605Lo L1605Hi L1605Cq L1605Wq

def L1605W : Fin 6 → PInt := rad2W L1605Cert

theorem L1605W_le : ∀ i, (L1605Cert.wq i).toQ ≤ (L1605W i).toQ := rad2W_le _

theorem L1605W_nonneg : ∀ i, 0 ≤ (L1605Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1605Wq i).toQ := by fin_cases i <;> norm_num [L1605Wq, QR.toQ]
  exact h

theorem L1605Shape : L1605Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1605Hlo : ∀ i, ((L1605Lo i).toQ : ℝ) ≤ ((L1605Cq i).toQ : ℝ) := by
  intro i
  have h : (L1605Lo i).toQ ≤ (L1605Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1605Hhi : ∀ i, ((L1605Cq i).toQ : ℝ) ≤ ((L1605Hi i).toQ : ℝ) := by
  intro i
  have h : (L1605Cq i).toQ ≤ (L1605Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1605Hwlo : ∀ i, ((L1605Cq i).toQ : ℝ) - ((L1605Lo i).toQ : ℝ) ≤ ((L1605Wq i).toQ : ℝ) := by
  intro i
  have h : (L1605Cq i).toQ - (L1605Lo i).toQ ≤ (L1605Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1605Hwhi : ∀ i, ((L1605Hi i).toQ : ℝ) - ((L1605Cq i).toQ : ℝ) ≤ ((L1605Wq i).toQ : ℝ) := by
  intro i
  have h : (L1605Hi i).toQ - (L1605Cq i).toQ ≤ (L1605Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1605Ctx : NLCtx L1605Cert :=
  mkCtx L1605Cert L1605Hlo L1605Hhi L1605Hwlo L1605Hwhi

/-- **The packed terminal accepts `L1605`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1605Term : pCheckTerm L1605W L1605Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1605TermPos : ∀ x ∈ L1605Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1605Ctx) L1605W_le L1605W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1605Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1605Shape pshapes_len)
    L1605Shape hpos hfoldPS L1605Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1605Bank {x : Fin 6 → ℝ} (hx : x ∈ L1605Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1605TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1606 -/

def L1606Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1606Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1606Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1606Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1606Cert : NLICert6 := mkRad2Cert L1606Lo L1606Hi L1606Cq L1606Wq

def L1606W : Fin 6 → PInt := rad2W L1606Cert

theorem L1606W_le : ∀ i, (L1606Cert.wq i).toQ ≤ (L1606W i).toQ := rad2W_le _

theorem L1606W_nonneg : ∀ i, 0 ≤ (L1606Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1606Wq i).toQ := by fin_cases i <;> norm_num [L1606Wq, QR.toQ]
  exact h

theorem L1606Shape : L1606Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1606Hlo : ∀ i, ((L1606Lo i).toQ : ℝ) ≤ ((L1606Cq i).toQ : ℝ) := by
  intro i
  have h : (L1606Lo i).toQ ≤ (L1606Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1606Hhi : ∀ i, ((L1606Cq i).toQ : ℝ) ≤ ((L1606Hi i).toQ : ℝ) := by
  intro i
  have h : (L1606Cq i).toQ ≤ (L1606Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1606Hwlo : ∀ i, ((L1606Cq i).toQ : ℝ) - ((L1606Lo i).toQ : ℝ) ≤ ((L1606Wq i).toQ : ℝ) := by
  intro i
  have h : (L1606Cq i).toQ - (L1606Lo i).toQ ≤ (L1606Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1606Hwhi : ∀ i, ((L1606Hi i).toQ : ℝ) - ((L1606Cq i).toQ : ℝ) ≤ ((L1606Wq i).toQ : ℝ) := by
  intro i
  have h : (L1606Hi i).toQ - (L1606Cq i).toQ ≤ (L1606Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1606Ctx : NLCtx L1606Cert :=
  mkCtx L1606Cert L1606Hlo L1606Hhi L1606Hwlo L1606Hwhi

/-- **The packed terminal accepts `L1606`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1606Term : pCheckTerm L1606W L1606Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1606TermPos : ∀ x ∈ L1606Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1606Ctx) L1606W_le L1606W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1606Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1606Shape pshapes_len)
    L1606Shape hpos hfoldPS L1606Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1606Bank {x : Fin 6 → ℝ} (hx : x ∈ L1606Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1606TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1607 -/

def L1607Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1607Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1607Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1607Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1607Cert : NLICert6 := mkRad2Cert L1607Lo L1607Hi L1607Cq L1607Wq

def L1607W : Fin 6 → PInt := rad2W L1607Cert

theorem L1607W_le : ∀ i, (L1607Cert.wq i).toQ ≤ (L1607W i).toQ := rad2W_le _

theorem L1607W_nonneg : ∀ i, 0 ≤ (L1607Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1607Wq i).toQ := by fin_cases i <;> norm_num [L1607Wq, QR.toQ]
  exact h

theorem L1607Shape : L1607Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1607Hlo : ∀ i, ((L1607Lo i).toQ : ℝ) ≤ ((L1607Cq i).toQ : ℝ) := by
  intro i
  have h : (L1607Lo i).toQ ≤ (L1607Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1607Hhi : ∀ i, ((L1607Cq i).toQ : ℝ) ≤ ((L1607Hi i).toQ : ℝ) := by
  intro i
  have h : (L1607Cq i).toQ ≤ (L1607Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1607Hwlo : ∀ i, ((L1607Cq i).toQ : ℝ) - ((L1607Lo i).toQ : ℝ) ≤ ((L1607Wq i).toQ : ℝ) := by
  intro i
  have h : (L1607Cq i).toQ - (L1607Lo i).toQ ≤ (L1607Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1607Hwhi : ∀ i, ((L1607Hi i).toQ : ℝ) - ((L1607Cq i).toQ : ℝ) ≤ ((L1607Wq i).toQ : ℝ) := by
  intro i
  have h : (L1607Hi i).toQ - (L1607Cq i).toQ ≤ (L1607Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1607Ctx : NLCtx L1607Cert :=
  mkCtx L1607Cert L1607Hlo L1607Hhi L1607Hwlo L1607Hwhi

/-- **The packed terminal accepts `L1607`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1607Term : pCheckTerm L1607W L1607Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1607TermPos : ∀ x ∈ L1607Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1607Ctx) L1607W_le L1607W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1607Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1607Shape pshapes_len)
    L1607Shape hpos hfoldPS L1607Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1607Bank {x : Fin 6 → ℝ} (hx : x ∈ L1607Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1607TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1608 -/

def L1608Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1608Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1608Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1608Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1608Cert : NLICert6 := mkRad2Cert L1608Lo L1608Hi L1608Cq L1608Wq

def L1608W : Fin 6 → PInt := rad2W L1608Cert

theorem L1608W_le : ∀ i, (L1608Cert.wq i).toQ ≤ (L1608W i).toQ := rad2W_le _

theorem L1608W_nonneg : ∀ i, 0 ≤ (L1608Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1608Wq i).toQ := by fin_cases i <;> norm_num [L1608Wq, QR.toQ]
  exact h

theorem L1608Shape : L1608Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1608Hlo : ∀ i, ((L1608Lo i).toQ : ℝ) ≤ ((L1608Cq i).toQ : ℝ) := by
  intro i
  have h : (L1608Lo i).toQ ≤ (L1608Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1608Hhi : ∀ i, ((L1608Cq i).toQ : ℝ) ≤ ((L1608Hi i).toQ : ℝ) := by
  intro i
  have h : (L1608Cq i).toQ ≤ (L1608Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1608Hwlo : ∀ i, ((L1608Cq i).toQ : ℝ) - ((L1608Lo i).toQ : ℝ) ≤ ((L1608Wq i).toQ : ℝ) := by
  intro i
  have h : (L1608Cq i).toQ - (L1608Lo i).toQ ≤ (L1608Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1608Hwhi : ∀ i, ((L1608Hi i).toQ : ℝ) - ((L1608Cq i).toQ : ℝ) ≤ ((L1608Wq i).toQ : ℝ) := by
  intro i
  have h : (L1608Hi i).toQ - (L1608Cq i).toQ ≤ (L1608Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1608Ctx : NLCtx L1608Cert :=
  mkCtx L1608Cert L1608Hlo L1608Hhi L1608Hwlo L1608Hwhi

/-- **The packed terminal accepts `L1608`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1608Term : pCheckTerm L1608W L1608Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1608TermPos : ∀ x ∈ L1608Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1608Ctx) L1608W_le L1608W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1608Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1608Shape pshapes_len)
    L1608Shape hpos hfoldPS L1608Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1608Bank {x : Fin 6 → ℝ} (hx : x ∈ L1608Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1608TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1609 -/

def L1609Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1609Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1609Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1609Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1609Cert : NLICert6 := mkRad2Cert L1609Lo L1609Hi L1609Cq L1609Wq

def L1609W : Fin 6 → PInt := rad2W L1609Cert

theorem L1609W_le : ∀ i, (L1609Cert.wq i).toQ ≤ (L1609W i).toQ := rad2W_le _

theorem L1609W_nonneg : ∀ i, 0 ≤ (L1609Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1609Wq i).toQ := by fin_cases i <;> norm_num [L1609Wq, QR.toQ]
  exact h

theorem L1609Shape : L1609Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1609Hlo : ∀ i, ((L1609Lo i).toQ : ℝ) ≤ ((L1609Cq i).toQ : ℝ) := by
  intro i
  have h : (L1609Lo i).toQ ≤ (L1609Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1609Hhi : ∀ i, ((L1609Cq i).toQ : ℝ) ≤ ((L1609Hi i).toQ : ℝ) := by
  intro i
  have h : (L1609Cq i).toQ ≤ (L1609Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1609Hwlo : ∀ i, ((L1609Cq i).toQ : ℝ) - ((L1609Lo i).toQ : ℝ) ≤ ((L1609Wq i).toQ : ℝ) := by
  intro i
  have h : (L1609Cq i).toQ - (L1609Lo i).toQ ≤ (L1609Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1609Hwhi : ∀ i, ((L1609Hi i).toQ : ℝ) - ((L1609Cq i).toQ : ℝ) ≤ ((L1609Wq i).toQ : ℝ) := by
  intro i
  have h : (L1609Hi i).toQ - (L1609Cq i).toQ ≤ (L1609Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1609Ctx : NLCtx L1609Cert :=
  mkCtx L1609Cert L1609Hlo L1609Hhi L1609Hwlo L1609Hwhi

/-- **The packed terminal accepts `L1609`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1609Term : pCheckTerm L1609W L1609Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1609TermPos : ∀ x ∈ L1609Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1609Ctx) L1609W_le L1609W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1609Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1609Shape pshapes_len)
    L1609Shape hpos hfoldPS L1609Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1609Bank {x : Fin 6 → ℝ} (hx : x ∈ L1609Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1609TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1610 -/

def L1610Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1610Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1610Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1610Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1610Cert : NLICert6 := mkRad2Cert L1610Lo L1610Hi L1610Cq L1610Wq

def L1610W : Fin 6 → PInt := rad2W L1610Cert

theorem L1610W_le : ∀ i, (L1610Cert.wq i).toQ ≤ (L1610W i).toQ := rad2W_le _

theorem L1610W_nonneg : ∀ i, 0 ≤ (L1610Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1610Wq i).toQ := by fin_cases i <;> norm_num [L1610Wq, QR.toQ]
  exact h

theorem L1610Shape : L1610Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1610Hlo : ∀ i, ((L1610Lo i).toQ : ℝ) ≤ ((L1610Cq i).toQ : ℝ) := by
  intro i
  have h : (L1610Lo i).toQ ≤ (L1610Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1610Hhi : ∀ i, ((L1610Cq i).toQ : ℝ) ≤ ((L1610Hi i).toQ : ℝ) := by
  intro i
  have h : (L1610Cq i).toQ ≤ (L1610Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1610Hwlo : ∀ i, ((L1610Cq i).toQ : ℝ) - ((L1610Lo i).toQ : ℝ) ≤ ((L1610Wq i).toQ : ℝ) := by
  intro i
  have h : (L1610Cq i).toQ - (L1610Lo i).toQ ≤ (L1610Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1610Hwhi : ∀ i, ((L1610Hi i).toQ : ℝ) - ((L1610Cq i).toQ : ℝ) ≤ ((L1610Wq i).toQ : ℝ) := by
  intro i
  have h : (L1610Hi i).toQ - (L1610Cq i).toQ ≤ (L1610Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1610Ctx : NLCtx L1610Cert :=
  mkCtx L1610Cert L1610Hlo L1610Hhi L1610Hwlo L1610Hwhi

/-- **The packed terminal accepts `L1610`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1610Term : pCheckTerm L1610W L1610Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1610TermPos : ∀ x ∈ L1610Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1610Ctx) L1610W_le L1610W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1610Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1610Shape pshapes_len)
    L1610Shape hpos hfoldPS L1610Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1610Bank {x : Fin 6 → ℝ} (hx : x ∈ L1610Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1610TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1611 -/

def L1611Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1611Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1611Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1611Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1611Cert : NLICert6 := mkRad2Cert L1611Lo L1611Hi L1611Cq L1611Wq

def L1611W : Fin 6 → PInt := rad2W L1611Cert

theorem L1611W_le : ∀ i, (L1611Cert.wq i).toQ ≤ (L1611W i).toQ := rad2W_le _

theorem L1611W_nonneg : ∀ i, 0 ≤ (L1611Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1611Wq i).toQ := by fin_cases i <;> norm_num [L1611Wq, QR.toQ]
  exact h

theorem L1611Shape : L1611Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1611Hlo : ∀ i, ((L1611Lo i).toQ : ℝ) ≤ ((L1611Cq i).toQ : ℝ) := by
  intro i
  have h : (L1611Lo i).toQ ≤ (L1611Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1611Hhi : ∀ i, ((L1611Cq i).toQ : ℝ) ≤ ((L1611Hi i).toQ : ℝ) := by
  intro i
  have h : (L1611Cq i).toQ ≤ (L1611Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1611Hwlo : ∀ i, ((L1611Cq i).toQ : ℝ) - ((L1611Lo i).toQ : ℝ) ≤ ((L1611Wq i).toQ : ℝ) := by
  intro i
  have h : (L1611Cq i).toQ - (L1611Lo i).toQ ≤ (L1611Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1611Hwhi : ∀ i, ((L1611Hi i).toQ : ℝ) - ((L1611Cq i).toQ : ℝ) ≤ ((L1611Wq i).toQ : ℝ) := by
  intro i
  have h : (L1611Hi i).toQ - (L1611Cq i).toQ ≤ (L1611Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1611Ctx : NLCtx L1611Cert :=
  mkCtx L1611Cert L1611Hlo L1611Hhi L1611Hwlo L1611Hwhi

/-- **The packed terminal accepts `L1611`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1611Term : pCheckTerm L1611W L1611Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1611TermPos : ∀ x ∈ L1611Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1611Ctx) L1611W_le L1611W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1611Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1611Shape pshapes_len)
    L1611Shape hpos hfoldPS L1611Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1611Bank {x : Fin 6 → ℝ} (hx : x ∈ L1611Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1611TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1612 -/

def L1612Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1612Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1612Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1612Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1612Cert : NLICert6 := mkRad2Cert L1612Lo L1612Hi L1612Cq L1612Wq

def L1612W : Fin 6 → PInt := rad2W L1612Cert

theorem L1612W_le : ∀ i, (L1612Cert.wq i).toQ ≤ (L1612W i).toQ := rad2W_le _

theorem L1612W_nonneg : ∀ i, 0 ≤ (L1612Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1612Wq i).toQ := by fin_cases i <;> norm_num [L1612Wq, QR.toQ]
  exact h

theorem L1612Shape : L1612Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1612Hlo : ∀ i, ((L1612Lo i).toQ : ℝ) ≤ ((L1612Cq i).toQ : ℝ) := by
  intro i
  have h : (L1612Lo i).toQ ≤ (L1612Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1612Hhi : ∀ i, ((L1612Cq i).toQ : ℝ) ≤ ((L1612Hi i).toQ : ℝ) := by
  intro i
  have h : (L1612Cq i).toQ ≤ (L1612Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1612Hwlo : ∀ i, ((L1612Cq i).toQ : ℝ) - ((L1612Lo i).toQ : ℝ) ≤ ((L1612Wq i).toQ : ℝ) := by
  intro i
  have h : (L1612Cq i).toQ - (L1612Lo i).toQ ≤ (L1612Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1612Hwhi : ∀ i, ((L1612Hi i).toQ : ℝ) - ((L1612Cq i).toQ : ℝ) ≤ ((L1612Wq i).toQ : ℝ) := by
  intro i
  have h : (L1612Hi i).toQ - (L1612Cq i).toQ ≤ (L1612Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1612Ctx : NLCtx L1612Cert :=
  mkCtx L1612Cert L1612Hlo L1612Hhi L1612Hwlo L1612Hwhi

/-- **The packed terminal accepts `L1612`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1612Term : pCheckTerm L1612W L1612Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1612TermPos : ∀ x ∈ L1612Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1612Ctx) L1612W_le L1612W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1612Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1612Shape pshapes_len)
    L1612Shape hpos hfoldPS L1612Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1612Bank {x : Fin 6 → ℝ} (hx : x ∈ L1612Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1612TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1613 -/

def L1613Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1613Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1613Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1613Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1613Cert : NLICert6 := mkRad2Cert L1613Lo L1613Hi L1613Cq L1613Wq

def L1613W : Fin 6 → PInt := rad2W L1613Cert

theorem L1613W_le : ∀ i, (L1613Cert.wq i).toQ ≤ (L1613W i).toQ := rad2W_le _

theorem L1613W_nonneg : ∀ i, 0 ≤ (L1613Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1613Wq i).toQ := by fin_cases i <;> norm_num [L1613Wq, QR.toQ]
  exact h

theorem L1613Shape : L1613Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1613Hlo : ∀ i, ((L1613Lo i).toQ : ℝ) ≤ ((L1613Cq i).toQ : ℝ) := by
  intro i
  have h : (L1613Lo i).toQ ≤ (L1613Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1613Hhi : ∀ i, ((L1613Cq i).toQ : ℝ) ≤ ((L1613Hi i).toQ : ℝ) := by
  intro i
  have h : (L1613Cq i).toQ ≤ (L1613Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1613Hwlo : ∀ i, ((L1613Cq i).toQ : ℝ) - ((L1613Lo i).toQ : ℝ) ≤ ((L1613Wq i).toQ : ℝ) := by
  intro i
  have h : (L1613Cq i).toQ - (L1613Lo i).toQ ≤ (L1613Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1613Hwhi : ∀ i, ((L1613Hi i).toQ : ℝ) - ((L1613Cq i).toQ : ℝ) ≤ ((L1613Wq i).toQ : ℝ) := by
  intro i
  have h : (L1613Hi i).toQ - (L1613Cq i).toQ ≤ (L1613Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1613Ctx : NLCtx L1613Cert :=
  mkCtx L1613Cert L1613Hlo L1613Hhi L1613Hwlo L1613Hwhi

/-- **The packed terminal accepts `L1613`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1613Term : pCheckTerm L1613W L1613Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1613TermPos : ∀ x ∈ L1613Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1613Ctx) L1613W_le L1613W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1613Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1613Shape pshapes_len)
    L1613Shape hpos hfoldPS L1613Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1613Bank {x : Fin 6 → ℝ} (hx : x ∈ L1613Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1613TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1614 -/

def L1614Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1614Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1614Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1614Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1614Cert : NLICert6 := mkRad2Cert L1614Lo L1614Hi L1614Cq L1614Wq

def L1614W : Fin 6 → PInt := rad2W L1614Cert

theorem L1614W_le : ∀ i, (L1614Cert.wq i).toQ ≤ (L1614W i).toQ := rad2W_le _

theorem L1614W_nonneg : ∀ i, 0 ≤ (L1614Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1614Wq i).toQ := by fin_cases i <;> norm_num [L1614Wq, QR.toQ]
  exact h

theorem L1614Shape : L1614Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1614Hlo : ∀ i, ((L1614Lo i).toQ : ℝ) ≤ ((L1614Cq i).toQ : ℝ) := by
  intro i
  have h : (L1614Lo i).toQ ≤ (L1614Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1614Hhi : ∀ i, ((L1614Cq i).toQ : ℝ) ≤ ((L1614Hi i).toQ : ℝ) := by
  intro i
  have h : (L1614Cq i).toQ ≤ (L1614Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1614Hwlo : ∀ i, ((L1614Cq i).toQ : ℝ) - ((L1614Lo i).toQ : ℝ) ≤ ((L1614Wq i).toQ : ℝ) := by
  intro i
  have h : (L1614Cq i).toQ - (L1614Lo i).toQ ≤ (L1614Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1614Hwhi : ∀ i, ((L1614Hi i).toQ : ℝ) - ((L1614Cq i).toQ : ℝ) ≤ ((L1614Wq i).toQ : ℝ) := by
  intro i
  have h : (L1614Hi i).toQ - (L1614Cq i).toQ ≤ (L1614Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1614Ctx : NLCtx L1614Cert :=
  mkCtx L1614Cert L1614Hlo L1614Hhi L1614Hwlo L1614Hwhi

/-- **The packed terminal accepts `L1614`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1614Term : pCheckTerm L1614W L1614Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1614TermPos : ∀ x ∈ L1614Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1614Ctx) L1614W_le L1614W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1614Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1614Shape pshapes_len)
    L1614Shape hpos hfoldPS L1614Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1614Bank {x : Fin 6 → ℝ} (hx : x ∈ L1614Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1614TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1615 -/

def L1615Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1615Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1615Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1615Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1615Cert : NLICert6 := mkRad2Cert L1615Lo L1615Hi L1615Cq L1615Wq

def L1615W : Fin 6 → PInt := rad2W L1615Cert

theorem L1615W_le : ∀ i, (L1615Cert.wq i).toQ ≤ (L1615W i).toQ := rad2W_le _

theorem L1615W_nonneg : ∀ i, 0 ≤ (L1615Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1615Wq i).toQ := by fin_cases i <;> norm_num [L1615Wq, QR.toQ]
  exact h

theorem L1615Shape : L1615Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1615Hlo : ∀ i, ((L1615Lo i).toQ : ℝ) ≤ ((L1615Cq i).toQ : ℝ) := by
  intro i
  have h : (L1615Lo i).toQ ≤ (L1615Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1615Hhi : ∀ i, ((L1615Cq i).toQ : ℝ) ≤ ((L1615Hi i).toQ : ℝ) := by
  intro i
  have h : (L1615Cq i).toQ ≤ (L1615Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1615Hwlo : ∀ i, ((L1615Cq i).toQ : ℝ) - ((L1615Lo i).toQ : ℝ) ≤ ((L1615Wq i).toQ : ℝ) := by
  intro i
  have h : (L1615Cq i).toQ - (L1615Lo i).toQ ≤ (L1615Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1615Hwhi : ∀ i, ((L1615Hi i).toQ : ℝ) - ((L1615Cq i).toQ : ℝ) ≤ ((L1615Wq i).toQ : ℝ) := by
  intro i
  have h : (L1615Hi i).toQ - (L1615Cq i).toQ ≤ (L1615Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1615Ctx : NLCtx L1615Cert :=
  mkCtx L1615Cert L1615Hlo L1615Hhi L1615Hwlo L1615Hwhi

/-- **The packed terminal accepts `L1615`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1615Term : pCheckTerm L1615W L1615Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1615TermPos : ∀ x ∈ L1615Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1615Ctx) L1615W_le L1615W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1615Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1615Shape pshapes_len)
    L1615Shape hpos hfoldPS L1615Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1615Bank {x : Fin 6 → ℝ} (hx : x ∈ L1615Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1615TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
