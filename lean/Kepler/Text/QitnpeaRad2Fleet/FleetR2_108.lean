/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_108 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1728 -/

def L1728Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1728Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1728Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1728Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1728Cert : NLICert6 := mkRad2Cert L1728Lo L1728Hi L1728Cq L1728Wq

def L1728W : Fin 6 → PInt := rad2W L1728Cert

theorem L1728W_le : ∀ i, (L1728Cert.wq i).toQ ≤ (L1728W i).toQ := rad2W_le _

theorem L1728W_nonneg : ∀ i, 0 ≤ (L1728Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1728Wq i).toQ := by fin_cases i <;> norm_num [L1728Wq, QR.toQ]
  exact h

theorem L1728Shape : L1728Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1728Hlo : ∀ i, ((L1728Lo i).toQ : ℝ) ≤ ((L1728Cq i).toQ : ℝ) := by
  intro i
  have h : (L1728Lo i).toQ ≤ (L1728Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1728Hhi : ∀ i, ((L1728Cq i).toQ : ℝ) ≤ ((L1728Hi i).toQ : ℝ) := by
  intro i
  have h : (L1728Cq i).toQ ≤ (L1728Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1728Hwlo : ∀ i, ((L1728Cq i).toQ : ℝ) - ((L1728Lo i).toQ : ℝ) ≤ ((L1728Wq i).toQ : ℝ) := by
  intro i
  have h : (L1728Cq i).toQ - (L1728Lo i).toQ ≤ (L1728Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1728Hwhi : ∀ i, ((L1728Hi i).toQ : ℝ) - ((L1728Cq i).toQ : ℝ) ≤ ((L1728Wq i).toQ : ℝ) := by
  intro i
  have h : (L1728Hi i).toQ - (L1728Cq i).toQ ≤ (L1728Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1728Ctx : NLCtx L1728Cert :=
  mkCtx L1728Cert L1728Hlo L1728Hhi L1728Hwlo L1728Hwhi

/-- **The packed terminal accepts `L1728`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1728Term : pCheckTerm L1728W L1728Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1728TermPos : ∀ x ∈ L1728Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1728Ctx) L1728W_le L1728W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1728Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1728Shape pshapes_len)
    L1728Shape hpos hfoldPS L1728Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1728Bank {x : Fin 6 → ℝ} (hx : x ∈ L1728Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1728TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1729 -/

def L1729Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1729Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1729Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1729Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1729Cert : NLICert6 := mkRad2Cert L1729Lo L1729Hi L1729Cq L1729Wq

def L1729W : Fin 6 → PInt := rad2W L1729Cert

theorem L1729W_le : ∀ i, (L1729Cert.wq i).toQ ≤ (L1729W i).toQ := rad2W_le _

theorem L1729W_nonneg : ∀ i, 0 ≤ (L1729Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1729Wq i).toQ := by fin_cases i <;> norm_num [L1729Wq, QR.toQ]
  exact h

theorem L1729Shape : L1729Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1729Hlo : ∀ i, ((L1729Lo i).toQ : ℝ) ≤ ((L1729Cq i).toQ : ℝ) := by
  intro i
  have h : (L1729Lo i).toQ ≤ (L1729Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1729Hhi : ∀ i, ((L1729Cq i).toQ : ℝ) ≤ ((L1729Hi i).toQ : ℝ) := by
  intro i
  have h : (L1729Cq i).toQ ≤ (L1729Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1729Hwlo : ∀ i, ((L1729Cq i).toQ : ℝ) - ((L1729Lo i).toQ : ℝ) ≤ ((L1729Wq i).toQ : ℝ) := by
  intro i
  have h : (L1729Cq i).toQ - (L1729Lo i).toQ ≤ (L1729Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1729Hwhi : ∀ i, ((L1729Hi i).toQ : ℝ) - ((L1729Cq i).toQ : ℝ) ≤ ((L1729Wq i).toQ : ℝ) := by
  intro i
  have h : (L1729Hi i).toQ - (L1729Cq i).toQ ≤ (L1729Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1729Ctx : NLCtx L1729Cert :=
  mkCtx L1729Cert L1729Hlo L1729Hhi L1729Hwlo L1729Hwhi

/-- **The packed terminal accepts `L1729`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1729Term : pCheckTerm L1729W L1729Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1729TermPos : ∀ x ∈ L1729Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1729Ctx) L1729W_le L1729W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1729Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1729Shape pshapes_len)
    L1729Shape hpos hfoldPS L1729Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1729Bank {x : Fin 6 → ℝ} (hx : x ∈ L1729Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1729TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1730 -/

def L1730Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1730Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1730Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1730Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1730Cert : NLICert6 := mkRad2Cert L1730Lo L1730Hi L1730Cq L1730Wq

def L1730W : Fin 6 → PInt := rad2W L1730Cert

theorem L1730W_le : ∀ i, (L1730Cert.wq i).toQ ≤ (L1730W i).toQ := rad2W_le _

theorem L1730W_nonneg : ∀ i, 0 ≤ (L1730Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1730Wq i).toQ := by fin_cases i <;> norm_num [L1730Wq, QR.toQ]
  exact h

theorem L1730Shape : L1730Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1730Hlo : ∀ i, ((L1730Lo i).toQ : ℝ) ≤ ((L1730Cq i).toQ : ℝ) := by
  intro i
  have h : (L1730Lo i).toQ ≤ (L1730Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1730Hhi : ∀ i, ((L1730Cq i).toQ : ℝ) ≤ ((L1730Hi i).toQ : ℝ) := by
  intro i
  have h : (L1730Cq i).toQ ≤ (L1730Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1730Hwlo : ∀ i, ((L1730Cq i).toQ : ℝ) - ((L1730Lo i).toQ : ℝ) ≤ ((L1730Wq i).toQ : ℝ) := by
  intro i
  have h : (L1730Cq i).toQ - (L1730Lo i).toQ ≤ (L1730Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1730Hwhi : ∀ i, ((L1730Hi i).toQ : ℝ) - ((L1730Cq i).toQ : ℝ) ≤ ((L1730Wq i).toQ : ℝ) := by
  intro i
  have h : (L1730Hi i).toQ - (L1730Cq i).toQ ≤ (L1730Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1730Ctx : NLCtx L1730Cert :=
  mkCtx L1730Cert L1730Hlo L1730Hhi L1730Hwlo L1730Hwhi

/-- **The packed terminal accepts `L1730`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1730Term : pCheckTerm L1730W L1730Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1730TermPos : ∀ x ∈ L1730Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1730Ctx) L1730W_le L1730W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1730Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1730Shape pshapes_len)
    L1730Shape hpos hfoldPS L1730Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1730Bank {x : Fin 6 → ℝ} (hx : x ∈ L1730Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1730TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1731 -/

def L1731Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1731Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1731Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1731Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1731Cert : NLICert6 := mkRad2Cert L1731Lo L1731Hi L1731Cq L1731Wq

def L1731W : Fin 6 → PInt := rad2W L1731Cert

theorem L1731W_le : ∀ i, (L1731Cert.wq i).toQ ≤ (L1731W i).toQ := rad2W_le _

theorem L1731W_nonneg : ∀ i, 0 ≤ (L1731Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1731Wq i).toQ := by fin_cases i <;> norm_num [L1731Wq, QR.toQ]
  exact h

theorem L1731Shape : L1731Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1731Hlo : ∀ i, ((L1731Lo i).toQ : ℝ) ≤ ((L1731Cq i).toQ : ℝ) := by
  intro i
  have h : (L1731Lo i).toQ ≤ (L1731Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1731Hhi : ∀ i, ((L1731Cq i).toQ : ℝ) ≤ ((L1731Hi i).toQ : ℝ) := by
  intro i
  have h : (L1731Cq i).toQ ≤ (L1731Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1731Hwlo : ∀ i, ((L1731Cq i).toQ : ℝ) - ((L1731Lo i).toQ : ℝ) ≤ ((L1731Wq i).toQ : ℝ) := by
  intro i
  have h : (L1731Cq i).toQ - (L1731Lo i).toQ ≤ (L1731Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1731Hwhi : ∀ i, ((L1731Hi i).toQ : ℝ) - ((L1731Cq i).toQ : ℝ) ≤ ((L1731Wq i).toQ : ℝ) := by
  intro i
  have h : (L1731Hi i).toQ - (L1731Cq i).toQ ≤ (L1731Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1731Ctx : NLCtx L1731Cert :=
  mkCtx L1731Cert L1731Hlo L1731Hhi L1731Hwlo L1731Hwhi

/-- **The packed terminal accepts `L1731`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1731Term : pCheckTerm L1731W L1731Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1731TermPos : ∀ x ∈ L1731Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1731Ctx) L1731W_le L1731W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1731Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1731Shape pshapes_len)
    L1731Shape hpos hfoldPS L1731Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1731Bank {x : Fin 6 → ℝ} (hx : x ∈ L1731Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1731TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1732 -/

def L1732Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1732Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1732Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1732Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1732Cert : NLICert6 := mkRad2Cert L1732Lo L1732Hi L1732Cq L1732Wq

def L1732W : Fin 6 → PInt := rad2W L1732Cert

theorem L1732W_le : ∀ i, (L1732Cert.wq i).toQ ≤ (L1732W i).toQ := rad2W_le _

theorem L1732W_nonneg : ∀ i, 0 ≤ (L1732Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1732Wq i).toQ := by fin_cases i <;> norm_num [L1732Wq, QR.toQ]
  exact h

theorem L1732Shape : L1732Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1732Hlo : ∀ i, ((L1732Lo i).toQ : ℝ) ≤ ((L1732Cq i).toQ : ℝ) := by
  intro i
  have h : (L1732Lo i).toQ ≤ (L1732Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1732Hhi : ∀ i, ((L1732Cq i).toQ : ℝ) ≤ ((L1732Hi i).toQ : ℝ) := by
  intro i
  have h : (L1732Cq i).toQ ≤ (L1732Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1732Hwlo : ∀ i, ((L1732Cq i).toQ : ℝ) - ((L1732Lo i).toQ : ℝ) ≤ ((L1732Wq i).toQ : ℝ) := by
  intro i
  have h : (L1732Cq i).toQ - (L1732Lo i).toQ ≤ (L1732Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1732Hwhi : ∀ i, ((L1732Hi i).toQ : ℝ) - ((L1732Cq i).toQ : ℝ) ≤ ((L1732Wq i).toQ : ℝ) := by
  intro i
  have h : (L1732Hi i).toQ - (L1732Cq i).toQ ≤ (L1732Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1732Ctx : NLCtx L1732Cert :=
  mkCtx L1732Cert L1732Hlo L1732Hhi L1732Hwlo L1732Hwhi

/-- **The packed terminal accepts `L1732`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1732Term : pCheckTerm L1732W L1732Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1732TermPos : ∀ x ∈ L1732Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1732Ctx) L1732W_le L1732W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1732Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1732Shape pshapes_len)
    L1732Shape hpos hfoldPS L1732Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1732Bank {x : Fin 6 → ℝ} (hx : x ∈ L1732Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1732TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1733 -/

def L1733Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1733Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1733Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1733Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1733Cert : NLICert6 := mkRad2Cert L1733Lo L1733Hi L1733Cq L1733Wq

def L1733W : Fin 6 → PInt := rad2W L1733Cert

theorem L1733W_le : ∀ i, (L1733Cert.wq i).toQ ≤ (L1733W i).toQ := rad2W_le _

theorem L1733W_nonneg : ∀ i, 0 ≤ (L1733Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1733Wq i).toQ := by fin_cases i <;> norm_num [L1733Wq, QR.toQ]
  exact h

theorem L1733Shape : L1733Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1733Hlo : ∀ i, ((L1733Lo i).toQ : ℝ) ≤ ((L1733Cq i).toQ : ℝ) := by
  intro i
  have h : (L1733Lo i).toQ ≤ (L1733Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1733Hhi : ∀ i, ((L1733Cq i).toQ : ℝ) ≤ ((L1733Hi i).toQ : ℝ) := by
  intro i
  have h : (L1733Cq i).toQ ≤ (L1733Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1733Hwlo : ∀ i, ((L1733Cq i).toQ : ℝ) - ((L1733Lo i).toQ : ℝ) ≤ ((L1733Wq i).toQ : ℝ) := by
  intro i
  have h : (L1733Cq i).toQ - (L1733Lo i).toQ ≤ (L1733Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1733Hwhi : ∀ i, ((L1733Hi i).toQ : ℝ) - ((L1733Cq i).toQ : ℝ) ≤ ((L1733Wq i).toQ : ℝ) := by
  intro i
  have h : (L1733Hi i).toQ - (L1733Cq i).toQ ≤ (L1733Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1733Ctx : NLCtx L1733Cert :=
  mkCtx L1733Cert L1733Hlo L1733Hhi L1733Hwlo L1733Hwhi

/-- **The packed terminal accepts `L1733`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1733Term : pCheckTerm L1733W L1733Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1733TermPos : ∀ x ∈ L1733Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1733Ctx) L1733W_le L1733W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1733Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1733Shape pshapes_len)
    L1733Shape hpos hfoldPS L1733Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1733Bank {x : Fin 6 → ℝ} (hx : x ∈ L1733Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1733TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1734 -/

def L1734Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1734Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1734Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1734Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1734Cert : NLICert6 := mkRad2Cert L1734Lo L1734Hi L1734Cq L1734Wq

def L1734W : Fin 6 → PInt := rad2W L1734Cert

theorem L1734W_le : ∀ i, (L1734Cert.wq i).toQ ≤ (L1734W i).toQ := rad2W_le _

theorem L1734W_nonneg : ∀ i, 0 ≤ (L1734Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1734Wq i).toQ := by fin_cases i <;> norm_num [L1734Wq, QR.toQ]
  exact h

theorem L1734Shape : L1734Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1734Hlo : ∀ i, ((L1734Lo i).toQ : ℝ) ≤ ((L1734Cq i).toQ : ℝ) := by
  intro i
  have h : (L1734Lo i).toQ ≤ (L1734Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1734Hhi : ∀ i, ((L1734Cq i).toQ : ℝ) ≤ ((L1734Hi i).toQ : ℝ) := by
  intro i
  have h : (L1734Cq i).toQ ≤ (L1734Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1734Hwlo : ∀ i, ((L1734Cq i).toQ : ℝ) - ((L1734Lo i).toQ : ℝ) ≤ ((L1734Wq i).toQ : ℝ) := by
  intro i
  have h : (L1734Cq i).toQ - (L1734Lo i).toQ ≤ (L1734Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1734Hwhi : ∀ i, ((L1734Hi i).toQ : ℝ) - ((L1734Cq i).toQ : ℝ) ≤ ((L1734Wq i).toQ : ℝ) := by
  intro i
  have h : (L1734Hi i).toQ - (L1734Cq i).toQ ≤ (L1734Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1734Ctx : NLCtx L1734Cert :=
  mkCtx L1734Cert L1734Hlo L1734Hhi L1734Hwlo L1734Hwhi

/-- **The packed terminal accepts `L1734`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1734Term : pCheckTerm L1734W L1734Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1734TermPos : ∀ x ∈ L1734Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1734Ctx) L1734W_le L1734W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1734Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1734Shape pshapes_len)
    L1734Shape hpos hfoldPS L1734Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1734Bank {x : Fin 6 → ℝ} (hx : x ∈ L1734Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1734TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1735 -/

def L1735Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1735Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1735Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1735Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1735Cert : NLICert6 := mkRad2Cert L1735Lo L1735Hi L1735Cq L1735Wq

def L1735W : Fin 6 → PInt := rad2W L1735Cert

theorem L1735W_le : ∀ i, (L1735Cert.wq i).toQ ≤ (L1735W i).toQ := rad2W_le _

theorem L1735W_nonneg : ∀ i, 0 ≤ (L1735Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1735Wq i).toQ := by fin_cases i <;> norm_num [L1735Wq, QR.toQ]
  exact h

theorem L1735Shape : L1735Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1735Hlo : ∀ i, ((L1735Lo i).toQ : ℝ) ≤ ((L1735Cq i).toQ : ℝ) := by
  intro i
  have h : (L1735Lo i).toQ ≤ (L1735Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1735Hhi : ∀ i, ((L1735Cq i).toQ : ℝ) ≤ ((L1735Hi i).toQ : ℝ) := by
  intro i
  have h : (L1735Cq i).toQ ≤ (L1735Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1735Hwlo : ∀ i, ((L1735Cq i).toQ : ℝ) - ((L1735Lo i).toQ : ℝ) ≤ ((L1735Wq i).toQ : ℝ) := by
  intro i
  have h : (L1735Cq i).toQ - (L1735Lo i).toQ ≤ (L1735Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1735Hwhi : ∀ i, ((L1735Hi i).toQ : ℝ) - ((L1735Cq i).toQ : ℝ) ≤ ((L1735Wq i).toQ : ℝ) := by
  intro i
  have h : (L1735Hi i).toQ - (L1735Cq i).toQ ≤ (L1735Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1735Ctx : NLCtx L1735Cert :=
  mkCtx L1735Cert L1735Hlo L1735Hhi L1735Hwlo L1735Hwhi

/-- **The packed terminal accepts `L1735`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1735Term : pCheckTerm L1735W L1735Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1735TermPos : ∀ x ∈ L1735Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1735Ctx) L1735W_le L1735W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1735Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1735Shape pshapes_len)
    L1735Shape hpos hfoldPS L1735Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1735Bank {x : Fin 6 → ℝ} (hx : x ∈ L1735Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1735TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1736 -/

def L1736Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1736Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1736Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1736Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1736Cert : NLICert6 := mkRad2Cert L1736Lo L1736Hi L1736Cq L1736Wq

def L1736W : Fin 6 → PInt := rad2W L1736Cert

theorem L1736W_le : ∀ i, (L1736Cert.wq i).toQ ≤ (L1736W i).toQ := rad2W_le _

theorem L1736W_nonneg : ∀ i, 0 ≤ (L1736Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1736Wq i).toQ := by fin_cases i <;> norm_num [L1736Wq, QR.toQ]
  exact h

theorem L1736Shape : L1736Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1736Hlo : ∀ i, ((L1736Lo i).toQ : ℝ) ≤ ((L1736Cq i).toQ : ℝ) := by
  intro i
  have h : (L1736Lo i).toQ ≤ (L1736Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1736Hhi : ∀ i, ((L1736Cq i).toQ : ℝ) ≤ ((L1736Hi i).toQ : ℝ) := by
  intro i
  have h : (L1736Cq i).toQ ≤ (L1736Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1736Hwlo : ∀ i, ((L1736Cq i).toQ : ℝ) - ((L1736Lo i).toQ : ℝ) ≤ ((L1736Wq i).toQ : ℝ) := by
  intro i
  have h : (L1736Cq i).toQ - (L1736Lo i).toQ ≤ (L1736Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1736Hwhi : ∀ i, ((L1736Hi i).toQ : ℝ) - ((L1736Cq i).toQ : ℝ) ≤ ((L1736Wq i).toQ : ℝ) := by
  intro i
  have h : (L1736Hi i).toQ - (L1736Cq i).toQ ≤ (L1736Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1736Ctx : NLCtx L1736Cert :=
  mkCtx L1736Cert L1736Hlo L1736Hhi L1736Hwlo L1736Hwhi

/-- **The packed terminal accepts `L1736`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1736Term : pCheckTerm L1736W L1736Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1736TermPos : ∀ x ∈ L1736Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1736Ctx) L1736W_le L1736W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1736Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1736Shape pshapes_len)
    L1736Shape hpos hfoldPS L1736Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1736Bank {x : Fin 6 → ℝ} (hx : x ∈ L1736Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1736TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1737 -/

def L1737Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1737Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1737Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1737Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1737Cert : NLICert6 := mkRad2Cert L1737Lo L1737Hi L1737Cq L1737Wq

def L1737W : Fin 6 → PInt := rad2W L1737Cert

theorem L1737W_le : ∀ i, (L1737Cert.wq i).toQ ≤ (L1737W i).toQ := rad2W_le _

theorem L1737W_nonneg : ∀ i, 0 ≤ (L1737Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1737Wq i).toQ := by fin_cases i <;> norm_num [L1737Wq, QR.toQ]
  exact h

theorem L1737Shape : L1737Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1737Hlo : ∀ i, ((L1737Lo i).toQ : ℝ) ≤ ((L1737Cq i).toQ : ℝ) := by
  intro i
  have h : (L1737Lo i).toQ ≤ (L1737Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1737Hhi : ∀ i, ((L1737Cq i).toQ : ℝ) ≤ ((L1737Hi i).toQ : ℝ) := by
  intro i
  have h : (L1737Cq i).toQ ≤ (L1737Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1737Hwlo : ∀ i, ((L1737Cq i).toQ : ℝ) - ((L1737Lo i).toQ : ℝ) ≤ ((L1737Wq i).toQ : ℝ) := by
  intro i
  have h : (L1737Cq i).toQ - (L1737Lo i).toQ ≤ (L1737Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1737Hwhi : ∀ i, ((L1737Hi i).toQ : ℝ) - ((L1737Cq i).toQ : ℝ) ≤ ((L1737Wq i).toQ : ℝ) := by
  intro i
  have h : (L1737Hi i).toQ - (L1737Cq i).toQ ≤ (L1737Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1737Ctx : NLCtx L1737Cert :=
  mkCtx L1737Cert L1737Hlo L1737Hhi L1737Hwlo L1737Hwhi

/-- **The packed terminal accepts `L1737`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1737Term : pCheckTerm L1737W L1737Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1737TermPos : ∀ x ∈ L1737Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1737Ctx) L1737W_le L1737W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1737Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1737Shape pshapes_len)
    L1737Shape hpos hfoldPS L1737Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1737Bank {x : Fin 6 → ℝ} (hx : x ∈ L1737Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1737TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1738 -/

def L1738Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1738Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1738Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1738Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1738Cert : NLICert6 := mkRad2Cert L1738Lo L1738Hi L1738Cq L1738Wq

def L1738W : Fin 6 → PInt := rad2W L1738Cert

theorem L1738W_le : ∀ i, (L1738Cert.wq i).toQ ≤ (L1738W i).toQ := rad2W_le _

theorem L1738W_nonneg : ∀ i, 0 ≤ (L1738Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1738Wq i).toQ := by fin_cases i <;> norm_num [L1738Wq, QR.toQ]
  exact h

theorem L1738Shape : L1738Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1738Hlo : ∀ i, ((L1738Lo i).toQ : ℝ) ≤ ((L1738Cq i).toQ : ℝ) := by
  intro i
  have h : (L1738Lo i).toQ ≤ (L1738Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1738Hhi : ∀ i, ((L1738Cq i).toQ : ℝ) ≤ ((L1738Hi i).toQ : ℝ) := by
  intro i
  have h : (L1738Cq i).toQ ≤ (L1738Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1738Hwlo : ∀ i, ((L1738Cq i).toQ : ℝ) - ((L1738Lo i).toQ : ℝ) ≤ ((L1738Wq i).toQ : ℝ) := by
  intro i
  have h : (L1738Cq i).toQ - (L1738Lo i).toQ ≤ (L1738Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1738Hwhi : ∀ i, ((L1738Hi i).toQ : ℝ) - ((L1738Cq i).toQ : ℝ) ≤ ((L1738Wq i).toQ : ℝ) := by
  intro i
  have h : (L1738Hi i).toQ - (L1738Cq i).toQ ≤ (L1738Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1738Ctx : NLCtx L1738Cert :=
  mkCtx L1738Cert L1738Hlo L1738Hhi L1738Hwlo L1738Hwhi

/-- **The packed terminal accepts `L1738`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1738Term : pCheckTerm L1738W L1738Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1738TermPos : ∀ x ∈ L1738Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1738Ctx) L1738W_le L1738W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1738Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1738Shape pshapes_len)
    L1738Shape hpos hfoldPS L1738Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1738Bank {x : Fin 6 → ℝ} (hx : x ∈ L1738Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1738TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1739 -/

def L1739Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1739Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1739Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1739Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1739Cert : NLICert6 := mkRad2Cert L1739Lo L1739Hi L1739Cq L1739Wq

def L1739W : Fin 6 → PInt := rad2W L1739Cert

theorem L1739W_le : ∀ i, (L1739Cert.wq i).toQ ≤ (L1739W i).toQ := rad2W_le _

theorem L1739W_nonneg : ∀ i, 0 ≤ (L1739Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1739Wq i).toQ := by fin_cases i <;> norm_num [L1739Wq, QR.toQ]
  exact h

theorem L1739Shape : L1739Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1739Hlo : ∀ i, ((L1739Lo i).toQ : ℝ) ≤ ((L1739Cq i).toQ : ℝ) := by
  intro i
  have h : (L1739Lo i).toQ ≤ (L1739Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1739Hhi : ∀ i, ((L1739Cq i).toQ : ℝ) ≤ ((L1739Hi i).toQ : ℝ) := by
  intro i
  have h : (L1739Cq i).toQ ≤ (L1739Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1739Hwlo : ∀ i, ((L1739Cq i).toQ : ℝ) - ((L1739Lo i).toQ : ℝ) ≤ ((L1739Wq i).toQ : ℝ) := by
  intro i
  have h : (L1739Cq i).toQ - (L1739Lo i).toQ ≤ (L1739Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1739Hwhi : ∀ i, ((L1739Hi i).toQ : ℝ) - ((L1739Cq i).toQ : ℝ) ≤ ((L1739Wq i).toQ : ℝ) := by
  intro i
  have h : (L1739Hi i).toQ - (L1739Cq i).toQ ≤ (L1739Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1739Ctx : NLCtx L1739Cert :=
  mkCtx L1739Cert L1739Hlo L1739Hhi L1739Hwlo L1739Hwhi

/-- **The packed terminal accepts `L1739`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1739Term : pCheckTerm L1739W L1739Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1739TermPos : ∀ x ∈ L1739Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1739Ctx) L1739W_le L1739W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1739Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1739Shape pshapes_len)
    L1739Shape hpos hfoldPS L1739Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1739Bank {x : Fin 6 → ℝ} (hx : x ∈ L1739Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1739TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1740 -/

def L1740Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1740Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1740Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1740Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1740Cert : NLICert6 := mkRad2Cert L1740Lo L1740Hi L1740Cq L1740Wq

def L1740W : Fin 6 → PInt := rad2W L1740Cert

theorem L1740W_le : ∀ i, (L1740Cert.wq i).toQ ≤ (L1740W i).toQ := rad2W_le _

theorem L1740W_nonneg : ∀ i, 0 ≤ (L1740Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1740Wq i).toQ := by fin_cases i <;> norm_num [L1740Wq, QR.toQ]
  exact h

theorem L1740Shape : L1740Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1740Hlo : ∀ i, ((L1740Lo i).toQ : ℝ) ≤ ((L1740Cq i).toQ : ℝ) := by
  intro i
  have h : (L1740Lo i).toQ ≤ (L1740Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1740Hhi : ∀ i, ((L1740Cq i).toQ : ℝ) ≤ ((L1740Hi i).toQ : ℝ) := by
  intro i
  have h : (L1740Cq i).toQ ≤ (L1740Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1740Hwlo : ∀ i, ((L1740Cq i).toQ : ℝ) - ((L1740Lo i).toQ : ℝ) ≤ ((L1740Wq i).toQ : ℝ) := by
  intro i
  have h : (L1740Cq i).toQ - (L1740Lo i).toQ ≤ (L1740Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1740Hwhi : ∀ i, ((L1740Hi i).toQ : ℝ) - ((L1740Cq i).toQ : ℝ) ≤ ((L1740Wq i).toQ : ℝ) := by
  intro i
  have h : (L1740Hi i).toQ - (L1740Cq i).toQ ≤ (L1740Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1740Ctx : NLCtx L1740Cert :=
  mkCtx L1740Cert L1740Hlo L1740Hhi L1740Hwlo L1740Hwhi

/-- **The packed terminal accepts `L1740`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1740Term : pCheckTerm L1740W L1740Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1740TermPos : ∀ x ∈ L1740Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1740Ctx) L1740W_le L1740W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1740Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1740Shape pshapes_len)
    L1740Shape hpos hfoldPS L1740Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1740Bank {x : Fin 6 → ℝ} (hx : x ∈ L1740Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1740TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1741 -/

def L1741Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1741Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1741Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1741Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1741Cert : NLICert6 := mkRad2Cert L1741Lo L1741Hi L1741Cq L1741Wq

def L1741W : Fin 6 → PInt := rad2W L1741Cert

theorem L1741W_le : ∀ i, (L1741Cert.wq i).toQ ≤ (L1741W i).toQ := rad2W_le _

theorem L1741W_nonneg : ∀ i, 0 ≤ (L1741Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1741Wq i).toQ := by fin_cases i <;> norm_num [L1741Wq, QR.toQ]
  exact h

theorem L1741Shape : L1741Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1741Hlo : ∀ i, ((L1741Lo i).toQ : ℝ) ≤ ((L1741Cq i).toQ : ℝ) := by
  intro i
  have h : (L1741Lo i).toQ ≤ (L1741Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1741Hhi : ∀ i, ((L1741Cq i).toQ : ℝ) ≤ ((L1741Hi i).toQ : ℝ) := by
  intro i
  have h : (L1741Cq i).toQ ≤ (L1741Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1741Hwlo : ∀ i, ((L1741Cq i).toQ : ℝ) - ((L1741Lo i).toQ : ℝ) ≤ ((L1741Wq i).toQ : ℝ) := by
  intro i
  have h : (L1741Cq i).toQ - (L1741Lo i).toQ ≤ (L1741Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1741Hwhi : ∀ i, ((L1741Hi i).toQ : ℝ) - ((L1741Cq i).toQ : ℝ) ≤ ((L1741Wq i).toQ : ℝ) := by
  intro i
  have h : (L1741Hi i).toQ - (L1741Cq i).toQ ≤ (L1741Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1741Ctx : NLCtx L1741Cert :=
  mkCtx L1741Cert L1741Hlo L1741Hhi L1741Hwlo L1741Hwhi

/-- **The packed terminal accepts `L1741`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1741Term : pCheckTerm L1741W L1741Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1741TermPos : ∀ x ∈ L1741Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1741Ctx) L1741W_le L1741W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1741Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1741Shape pshapes_len)
    L1741Shape hpos hfoldPS L1741Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1741Bank {x : Fin 6 → ℝ} (hx : x ∈ L1741Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1741TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1742 -/

def L1742Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1742Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1742Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1742Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1742Cert : NLICert6 := mkRad2Cert L1742Lo L1742Hi L1742Cq L1742Wq

def L1742W : Fin 6 → PInt := rad2W L1742Cert

theorem L1742W_le : ∀ i, (L1742Cert.wq i).toQ ≤ (L1742W i).toQ := rad2W_le _

theorem L1742W_nonneg : ∀ i, 0 ≤ (L1742Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1742Wq i).toQ := by fin_cases i <;> norm_num [L1742Wq, QR.toQ]
  exact h

theorem L1742Shape : L1742Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1742Hlo : ∀ i, ((L1742Lo i).toQ : ℝ) ≤ ((L1742Cq i).toQ : ℝ) := by
  intro i
  have h : (L1742Lo i).toQ ≤ (L1742Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1742Hhi : ∀ i, ((L1742Cq i).toQ : ℝ) ≤ ((L1742Hi i).toQ : ℝ) := by
  intro i
  have h : (L1742Cq i).toQ ≤ (L1742Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1742Hwlo : ∀ i, ((L1742Cq i).toQ : ℝ) - ((L1742Lo i).toQ : ℝ) ≤ ((L1742Wq i).toQ : ℝ) := by
  intro i
  have h : (L1742Cq i).toQ - (L1742Lo i).toQ ≤ (L1742Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1742Hwhi : ∀ i, ((L1742Hi i).toQ : ℝ) - ((L1742Cq i).toQ : ℝ) ≤ ((L1742Wq i).toQ : ℝ) := by
  intro i
  have h : (L1742Hi i).toQ - (L1742Cq i).toQ ≤ (L1742Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1742Ctx : NLCtx L1742Cert :=
  mkCtx L1742Cert L1742Hlo L1742Hhi L1742Hwlo L1742Hwhi

/-- **The packed terminal accepts `L1742`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1742Term : pCheckTerm L1742W L1742Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1742TermPos : ∀ x ∈ L1742Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1742Ctx) L1742W_le L1742W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1742Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1742Shape pshapes_len)
    L1742Shape hpos hfoldPS L1742Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1742Bank {x : Fin 6 → ℝ} (hx : x ∈ L1742Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1742TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1743 -/

def L1743Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1743Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1743Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1743Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1743Cert : NLICert6 := mkRad2Cert L1743Lo L1743Hi L1743Cq L1743Wq

def L1743W : Fin 6 → PInt := rad2W L1743Cert

theorem L1743W_le : ∀ i, (L1743Cert.wq i).toQ ≤ (L1743W i).toQ := rad2W_le _

theorem L1743W_nonneg : ∀ i, 0 ≤ (L1743Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1743Wq i).toQ := by fin_cases i <;> norm_num [L1743Wq, QR.toQ]
  exact h

theorem L1743Shape : L1743Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1743Hlo : ∀ i, ((L1743Lo i).toQ : ℝ) ≤ ((L1743Cq i).toQ : ℝ) := by
  intro i
  have h : (L1743Lo i).toQ ≤ (L1743Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1743Hhi : ∀ i, ((L1743Cq i).toQ : ℝ) ≤ ((L1743Hi i).toQ : ℝ) := by
  intro i
  have h : (L1743Cq i).toQ ≤ (L1743Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1743Hwlo : ∀ i, ((L1743Cq i).toQ : ℝ) - ((L1743Lo i).toQ : ℝ) ≤ ((L1743Wq i).toQ : ℝ) := by
  intro i
  have h : (L1743Cq i).toQ - (L1743Lo i).toQ ≤ (L1743Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1743Hwhi : ∀ i, ((L1743Hi i).toQ : ℝ) - ((L1743Cq i).toQ : ℝ) ≤ ((L1743Wq i).toQ : ℝ) := by
  intro i
  have h : (L1743Hi i).toQ - (L1743Cq i).toQ ≤ (L1743Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1743Ctx : NLCtx L1743Cert :=
  mkCtx L1743Cert L1743Hlo L1743Hhi L1743Hwlo L1743Hwhi

/-- **The packed terminal accepts `L1743`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1743Term : pCheckTerm L1743W L1743Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1743TermPos : ∀ x ∈ L1743Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1743Ctx) L1743W_le L1743W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1743Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1743Shape pshapes_len)
    L1743Shape hpos hfoldPS L1743Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1743Bank {x : Fin 6 → ℝ} (hx : x ∈ L1743Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1743TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
