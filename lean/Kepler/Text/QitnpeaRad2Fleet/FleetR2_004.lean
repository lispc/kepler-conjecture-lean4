/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_004 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0064 -/

def L0064Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0064Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0064Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0064Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0064Cert : NLICert6 := mkRad2Cert L0064Lo L0064Hi L0064Cq L0064Wq

def L0064W : Fin 6 → PInt := rad2W L0064Cert

theorem L0064W_le : ∀ i, (L0064Cert.wq i).toQ ≤ (L0064W i).toQ := rad2W_le _

theorem L0064W_nonneg : ∀ i, 0 ≤ (L0064Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0064Wq i).toQ := by fin_cases i <;> norm_num [L0064Wq, QR.toQ]
  exact h

theorem L0064Shape : L0064Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0064Hlo : ∀ i, ((L0064Lo i).toQ : ℝ) ≤ ((L0064Cq i).toQ : ℝ) := by
  intro i
  have h : (L0064Lo i).toQ ≤ (L0064Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0064Hhi : ∀ i, ((L0064Cq i).toQ : ℝ) ≤ ((L0064Hi i).toQ : ℝ) := by
  intro i
  have h : (L0064Cq i).toQ ≤ (L0064Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0064Hwlo : ∀ i, ((L0064Cq i).toQ : ℝ) - ((L0064Lo i).toQ : ℝ) ≤ ((L0064Wq i).toQ : ℝ) := by
  intro i
  have h : (L0064Cq i).toQ - (L0064Lo i).toQ ≤ (L0064Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0064Hwhi : ∀ i, ((L0064Hi i).toQ : ℝ) - ((L0064Cq i).toQ : ℝ) ≤ ((L0064Wq i).toQ : ℝ) := by
  intro i
  have h : (L0064Hi i).toQ - (L0064Cq i).toQ ≤ (L0064Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0064Ctx : NLCtx L0064Cert :=
  mkCtx L0064Cert L0064Hlo L0064Hhi L0064Hwlo L0064Hwhi

/-- **The packed terminal accepts `L0064`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0064Term : pCheckTerm L0064W L0064Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0064TermPos : ∀ x ∈ L0064Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0064Ctx) L0064W_le L0064W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0064Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0064Shape pshapes_len)
    L0064Shape hpos hfoldPS L0064Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0064Bank {x : Fin 6 → ℝ} (hx : x ∈ L0064Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0064TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0065 -/

def L0065Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0065Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0065Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0065Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0065Cert : NLICert6 := mkRad2Cert L0065Lo L0065Hi L0065Cq L0065Wq

def L0065W : Fin 6 → PInt := rad2W L0065Cert

theorem L0065W_le : ∀ i, (L0065Cert.wq i).toQ ≤ (L0065W i).toQ := rad2W_le _

theorem L0065W_nonneg : ∀ i, 0 ≤ (L0065Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0065Wq i).toQ := by fin_cases i <;> norm_num [L0065Wq, QR.toQ]
  exact h

theorem L0065Shape : L0065Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0065Hlo : ∀ i, ((L0065Lo i).toQ : ℝ) ≤ ((L0065Cq i).toQ : ℝ) := by
  intro i
  have h : (L0065Lo i).toQ ≤ (L0065Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0065Hhi : ∀ i, ((L0065Cq i).toQ : ℝ) ≤ ((L0065Hi i).toQ : ℝ) := by
  intro i
  have h : (L0065Cq i).toQ ≤ (L0065Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0065Hwlo : ∀ i, ((L0065Cq i).toQ : ℝ) - ((L0065Lo i).toQ : ℝ) ≤ ((L0065Wq i).toQ : ℝ) := by
  intro i
  have h : (L0065Cq i).toQ - (L0065Lo i).toQ ≤ (L0065Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0065Hwhi : ∀ i, ((L0065Hi i).toQ : ℝ) - ((L0065Cq i).toQ : ℝ) ≤ ((L0065Wq i).toQ : ℝ) := by
  intro i
  have h : (L0065Hi i).toQ - (L0065Cq i).toQ ≤ (L0065Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0065Ctx : NLCtx L0065Cert :=
  mkCtx L0065Cert L0065Hlo L0065Hhi L0065Hwlo L0065Hwhi

/-- **The packed terminal accepts `L0065`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0065Term : pCheckTerm L0065W L0065Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0065TermPos : ∀ x ∈ L0065Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0065Ctx) L0065W_le L0065W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0065Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0065Shape pshapes_len)
    L0065Shape hpos hfoldPS L0065Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0065Bank {x : Fin 6 → ℝ} (hx : x ∈ L0065Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0065TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0066 -/

def L0066Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0066Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0066Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0066Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0066Cert : NLICert6 := mkRad2Cert L0066Lo L0066Hi L0066Cq L0066Wq

def L0066W : Fin 6 → PInt := rad2W L0066Cert

theorem L0066W_le : ∀ i, (L0066Cert.wq i).toQ ≤ (L0066W i).toQ := rad2W_le _

theorem L0066W_nonneg : ∀ i, 0 ≤ (L0066Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0066Wq i).toQ := by fin_cases i <;> norm_num [L0066Wq, QR.toQ]
  exact h

theorem L0066Shape : L0066Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0066Hlo : ∀ i, ((L0066Lo i).toQ : ℝ) ≤ ((L0066Cq i).toQ : ℝ) := by
  intro i
  have h : (L0066Lo i).toQ ≤ (L0066Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0066Hhi : ∀ i, ((L0066Cq i).toQ : ℝ) ≤ ((L0066Hi i).toQ : ℝ) := by
  intro i
  have h : (L0066Cq i).toQ ≤ (L0066Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0066Hwlo : ∀ i, ((L0066Cq i).toQ : ℝ) - ((L0066Lo i).toQ : ℝ) ≤ ((L0066Wq i).toQ : ℝ) := by
  intro i
  have h : (L0066Cq i).toQ - (L0066Lo i).toQ ≤ (L0066Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0066Hwhi : ∀ i, ((L0066Hi i).toQ : ℝ) - ((L0066Cq i).toQ : ℝ) ≤ ((L0066Wq i).toQ : ℝ) := by
  intro i
  have h : (L0066Hi i).toQ - (L0066Cq i).toQ ≤ (L0066Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0066Ctx : NLCtx L0066Cert :=
  mkCtx L0066Cert L0066Hlo L0066Hhi L0066Hwlo L0066Hwhi

/-- **The packed terminal accepts `L0066`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0066Term : pCheckTerm L0066W L0066Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0066TermPos : ∀ x ∈ L0066Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0066Ctx) L0066W_le L0066W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0066Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0066Shape pshapes_len)
    L0066Shape hpos hfoldPS L0066Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0066Bank {x : Fin 6 → ℝ} (hx : x ∈ L0066Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0066TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0067 -/

def L0067Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0067Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0067Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0067Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0067Cert : NLICert6 := mkRad2Cert L0067Lo L0067Hi L0067Cq L0067Wq

def L0067W : Fin 6 → PInt := rad2W L0067Cert

theorem L0067W_le : ∀ i, (L0067Cert.wq i).toQ ≤ (L0067W i).toQ := rad2W_le _

theorem L0067W_nonneg : ∀ i, 0 ≤ (L0067Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0067Wq i).toQ := by fin_cases i <;> norm_num [L0067Wq, QR.toQ]
  exact h

theorem L0067Shape : L0067Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0067Hlo : ∀ i, ((L0067Lo i).toQ : ℝ) ≤ ((L0067Cq i).toQ : ℝ) := by
  intro i
  have h : (L0067Lo i).toQ ≤ (L0067Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0067Hhi : ∀ i, ((L0067Cq i).toQ : ℝ) ≤ ((L0067Hi i).toQ : ℝ) := by
  intro i
  have h : (L0067Cq i).toQ ≤ (L0067Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0067Hwlo : ∀ i, ((L0067Cq i).toQ : ℝ) - ((L0067Lo i).toQ : ℝ) ≤ ((L0067Wq i).toQ : ℝ) := by
  intro i
  have h : (L0067Cq i).toQ - (L0067Lo i).toQ ≤ (L0067Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0067Hwhi : ∀ i, ((L0067Hi i).toQ : ℝ) - ((L0067Cq i).toQ : ℝ) ≤ ((L0067Wq i).toQ : ℝ) := by
  intro i
  have h : (L0067Hi i).toQ - (L0067Cq i).toQ ≤ (L0067Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0067Ctx : NLCtx L0067Cert :=
  mkCtx L0067Cert L0067Hlo L0067Hhi L0067Hwlo L0067Hwhi

/-- **The packed terminal accepts `L0067`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0067Term : pCheckTerm L0067W L0067Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0067TermPos : ∀ x ∈ L0067Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0067Ctx) L0067W_le L0067W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0067Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0067Shape pshapes_len)
    L0067Shape hpos hfoldPS L0067Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0067Bank {x : Fin 6 → ℝ} (hx : x ∈ L0067Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0067TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0068 -/

def L0068Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0068Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0068Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0068Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0068Cert : NLICert6 := mkRad2Cert L0068Lo L0068Hi L0068Cq L0068Wq

def L0068W : Fin 6 → PInt := rad2W L0068Cert

theorem L0068W_le : ∀ i, (L0068Cert.wq i).toQ ≤ (L0068W i).toQ := rad2W_le _

theorem L0068W_nonneg : ∀ i, 0 ≤ (L0068Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0068Wq i).toQ := by fin_cases i <;> norm_num [L0068Wq, QR.toQ]
  exact h

theorem L0068Shape : L0068Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0068Hlo : ∀ i, ((L0068Lo i).toQ : ℝ) ≤ ((L0068Cq i).toQ : ℝ) := by
  intro i
  have h : (L0068Lo i).toQ ≤ (L0068Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0068Hhi : ∀ i, ((L0068Cq i).toQ : ℝ) ≤ ((L0068Hi i).toQ : ℝ) := by
  intro i
  have h : (L0068Cq i).toQ ≤ (L0068Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0068Hwlo : ∀ i, ((L0068Cq i).toQ : ℝ) - ((L0068Lo i).toQ : ℝ) ≤ ((L0068Wq i).toQ : ℝ) := by
  intro i
  have h : (L0068Cq i).toQ - (L0068Lo i).toQ ≤ (L0068Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0068Hwhi : ∀ i, ((L0068Hi i).toQ : ℝ) - ((L0068Cq i).toQ : ℝ) ≤ ((L0068Wq i).toQ : ℝ) := by
  intro i
  have h : (L0068Hi i).toQ - (L0068Cq i).toQ ≤ (L0068Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0068Ctx : NLCtx L0068Cert :=
  mkCtx L0068Cert L0068Hlo L0068Hhi L0068Hwlo L0068Hwhi

/-- **The packed terminal accepts `L0068`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0068Term : pCheckTerm L0068W L0068Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0068TermPos : ∀ x ∈ L0068Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0068Ctx) L0068W_le L0068W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0068Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0068Shape pshapes_len)
    L0068Shape hpos hfoldPS L0068Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0068Bank {x : Fin 6 → ℝ} (hx : x ∈ L0068Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0068TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0069 -/

def L0069Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0069Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0069Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0069Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0069Cert : NLICert6 := mkRad2Cert L0069Lo L0069Hi L0069Cq L0069Wq

def L0069W : Fin 6 → PInt := rad2W L0069Cert

theorem L0069W_le : ∀ i, (L0069Cert.wq i).toQ ≤ (L0069W i).toQ := rad2W_le _

theorem L0069W_nonneg : ∀ i, 0 ≤ (L0069Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0069Wq i).toQ := by fin_cases i <;> norm_num [L0069Wq, QR.toQ]
  exact h

theorem L0069Shape : L0069Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0069Hlo : ∀ i, ((L0069Lo i).toQ : ℝ) ≤ ((L0069Cq i).toQ : ℝ) := by
  intro i
  have h : (L0069Lo i).toQ ≤ (L0069Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0069Hhi : ∀ i, ((L0069Cq i).toQ : ℝ) ≤ ((L0069Hi i).toQ : ℝ) := by
  intro i
  have h : (L0069Cq i).toQ ≤ (L0069Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0069Hwlo : ∀ i, ((L0069Cq i).toQ : ℝ) - ((L0069Lo i).toQ : ℝ) ≤ ((L0069Wq i).toQ : ℝ) := by
  intro i
  have h : (L0069Cq i).toQ - (L0069Lo i).toQ ≤ (L0069Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0069Hwhi : ∀ i, ((L0069Hi i).toQ : ℝ) - ((L0069Cq i).toQ : ℝ) ≤ ((L0069Wq i).toQ : ℝ) := by
  intro i
  have h : (L0069Hi i).toQ - (L0069Cq i).toQ ≤ (L0069Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0069Ctx : NLCtx L0069Cert :=
  mkCtx L0069Cert L0069Hlo L0069Hhi L0069Hwlo L0069Hwhi

/-- **The packed terminal accepts `L0069`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0069Term : pCheckTerm L0069W L0069Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0069TermPos : ∀ x ∈ L0069Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0069Ctx) L0069W_le L0069W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0069Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0069Shape pshapes_len)
    L0069Shape hpos hfoldPS L0069Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0069Bank {x : Fin 6 → ℝ} (hx : x ∈ L0069Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0069TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0070 -/

def L0070Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0070Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0070Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0070Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0070Cert : NLICert6 := mkRad2Cert L0070Lo L0070Hi L0070Cq L0070Wq

def L0070W : Fin 6 → PInt := rad2W L0070Cert

theorem L0070W_le : ∀ i, (L0070Cert.wq i).toQ ≤ (L0070W i).toQ := rad2W_le _

theorem L0070W_nonneg : ∀ i, 0 ≤ (L0070Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0070Wq i).toQ := by fin_cases i <;> norm_num [L0070Wq, QR.toQ]
  exact h

theorem L0070Shape : L0070Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0070Hlo : ∀ i, ((L0070Lo i).toQ : ℝ) ≤ ((L0070Cq i).toQ : ℝ) := by
  intro i
  have h : (L0070Lo i).toQ ≤ (L0070Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0070Hhi : ∀ i, ((L0070Cq i).toQ : ℝ) ≤ ((L0070Hi i).toQ : ℝ) := by
  intro i
  have h : (L0070Cq i).toQ ≤ (L0070Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0070Hwlo : ∀ i, ((L0070Cq i).toQ : ℝ) - ((L0070Lo i).toQ : ℝ) ≤ ((L0070Wq i).toQ : ℝ) := by
  intro i
  have h : (L0070Cq i).toQ - (L0070Lo i).toQ ≤ (L0070Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0070Hwhi : ∀ i, ((L0070Hi i).toQ : ℝ) - ((L0070Cq i).toQ : ℝ) ≤ ((L0070Wq i).toQ : ℝ) := by
  intro i
  have h : (L0070Hi i).toQ - (L0070Cq i).toQ ≤ (L0070Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0070Ctx : NLCtx L0070Cert :=
  mkCtx L0070Cert L0070Hlo L0070Hhi L0070Hwlo L0070Hwhi

/-- **The packed terminal accepts `L0070`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0070Term : pCheckTerm L0070W L0070Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0070TermPos : ∀ x ∈ L0070Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0070Ctx) L0070W_le L0070W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0070Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0070Shape pshapes_len)
    L0070Shape hpos hfoldPS L0070Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0070Bank {x : Fin 6 → ℝ} (hx : x ∈ L0070Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0070TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0071 -/

def L0071Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0071Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0071Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0071Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0071Cert : NLICert6 := mkRad2Cert L0071Lo L0071Hi L0071Cq L0071Wq

def L0071W : Fin 6 → PInt := rad2W L0071Cert

theorem L0071W_le : ∀ i, (L0071Cert.wq i).toQ ≤ (L0071W i).toQ := rad2W_le _

theorem L0071W_nonneg : ∀ i, 0 ≤ (L0071Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0071Wq i).toQ := by fin_cases i <;> norm_num [L0071Wq, QR.toQ]
  exact h

theorem L0071Shape : L0071Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0071Hlo : ∀ i, ((L0071Lo i).toQ : ℝ) ≤ ((L0071Cq i).toQ : ℝ) := by
  intro i
  have h : (L0071Lo i).toQ ≤ (L0071Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0071Hhi : ∀ i, ((L0071Cq i).toQ : ℝ) ≤ ((L0071Hi i).toQ : ℝ) := by
  intro i
  have h : (L0071Cq i).toQ ≤ (L0071Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0071Hwlo : ∀ i, ((L0071Cq i).toQ : ℝ) - ((L0071Lo i).toQ : ℝ) ≤ ((L0071Wq i).toQ : ℝ) := by
  intro i
  have h : (L0071Cq i).toQ - (L0071Lo i).toQ ≤ (L0071Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0071Hwhi : ∀ i, ((L0071Hi i).toQ : ℝ) - ((L0071Cq i).toQ : ℝ) ≤ ((L0071Wq i).toQ : ℝ) := by
  intro i
  have h : (L0071Hi i).toQ - (L0071Cq i).toQ ≤ (L0071Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0071Ctx : NLCtx L0071Cert :=
  mkCtx L0071Cert L0071Hlo L0071Hhi L0071Hwlo L0071Hwhi

/-- **The packed terminal accepts `L0071`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0071Term : pCheckTerm L0071W L0071Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0071TermPos : ∀ x ∈ L0071Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0071Ctx) L0071W_le L0071W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0071Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0071Shape pshapes_len)
    L0071Shape hpos hfoldPS L0071Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0071Bank {x : Fin 6 → ℝ} (hx : x ∈ L0071Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0071TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0072 -/

def L0072Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0072Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0072Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0072Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0072Cert : NLICert6 := mkRad2Cert L0072Lo L0072Hi L0072Cq L0072Wq

def L0072W : Fin 6 → PInt := rad2W L0072Cert

theorem L0072W_le : ∀ i, (L0072Cert.wq i).toQ ≤ (L0072W i).toQ := rad2W_le _

theorem L0072W_nonneg : ∀ i, 0 ≤ (L0072Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0072Wq i).toQ := by fin_cases i <;> norm_num [L0072Wq, QR.toQ]
  exact h

theorem L0072Shape : L0072Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0072Hlo : ∀ i, ((L0072Lo i).toQ : ℝ) ≤ ((L0072Cq i).toQ : ℝ) := by
  intro i
  have h : (L0072Lo i).toQ ≤ (L0072Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0072Hhi : ∀ i, ((L0072Cq i).toQ : ℝ) ≤ ((L0072Hi i).toQ : ℝ) := by
  intro i
  have h : (L0072Cq i).toQ ≤ (L0072Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0072Hwlo : ∀ i, ((L0072Cq i).toQ : ℝ) - ((L0072Lo i).toQ : ℝ) ≤ ((L0072Wq i).toQ : ℝ) := by
  intro i
  have h : (L0072Cq i).toQ - (L0072Lo i).toQ ≤ (L0072Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0072Hwhi : ∀ i, ((L0072Hi i).toQ : ℝ) - ((L0072Cq i).toQ : ℝ) ≤ ((L0072Wq i).toQ : ℝ) := by
  intro i
  have h : (L0072Hi i).toQ - (L0072Cq i).toQ ≤ (L0072Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0072Ctx : NLCtx L0072Cert :=
  mkCtx L0072Cert L0072Hlo L0072Hhi L0072Hwlo L0072Hwhi

/-- **The packed terminal accepts `L0072`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0072Term : pCheckTerm L0072W L0072Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0072TermPos : ∀ x ∈ L0072Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0072Ctx) L0072W_le L0072W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0072Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0072Shape pshapes_len)
    L0072Shape hpos hfoldPS L0072Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0072Bank {x : Fin 6 → ℝ} (hx : x ∈ L0072Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0072TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0073 -/

def L0073Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0073Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0073Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0073Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0073Cert : NLICert6 := mkRad2Cert L0073Lo L0073Hi L0073Cq L0073Wq

def L0073W : Fin 6 → PInt := rad2W L0073Cert

theorem L0073W_le : ∀ i, (L0073Cert.wq i).toQ ≤ (L0073W i).toQ := rad2W_le _

theorem L0073W_nonneg : ∀ i, 0 ≤ (L0073Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0073Wq i).toQ := by fin_cases i <;> norm_num [L0073Wq, QR.toQ]
  exact h

theorem L0073Shape : L0073Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0073Hlo : ∀ i, ((L0073Lo i).toQ : ℝ) ≤ ((L0073Cq i).toQ : ℝ) := by
  intro i
  have h : (L0073Lo i).toQ ≤ (L0073Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0073Hhi : ∀ i, ((L0073Cq i).toQ : ℝ) ≤ ((L0073Hi i).toQ : ℝ) := by
  intro i
  have h : (L0073Cq i).toQ ≤ (L0073Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0073Hwlo : ∀ i, ((L0073Cq i).toQ : ℝ) - ((L0073Lo i).toQ : ℝ) ≤ ((L0073Wq i).toQ : ℝ) := by
  intro i
  have h : (L0073Cq i).toQ - (L0073Lo i).toQ ≤ (L0073Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0073Hwhi : ∀ i, ((L0073Hi i).toQ : ℝ) - ((L0073Cq i).toQ : ℝ) ≤ ((L0073Wq i).toQ : ℝ) := by
  intro i
  have h : (L0073Hi i).toQ - (L0073Cq i).toQ ≤ (L0073Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0073Ctx : NLCtx L0073Cert :=
  mkCtx L0073Cert L0073Hlo L0073Hhi L0073Hwlo L0073Hwhi

/-- **The packed terminal accepts `L0073`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0073Term : pCheckTerm L0073W L0073Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0073TermPos : ∀ x ∈ L0073Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0073Ctx) L0073W_le L0073W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0073Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0073Shape pshapes_len)
    L0073Shape hpos hfoldPS L0073Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0073Bank {x : Fin 6 → ℝ} (hx : x ∈ L0073Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0073TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0074 -/

def L0074Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0074Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0074Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0074Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0074Cert : NLICert6 := mkRad2Cert L0074Lo L0074Hi L0074Cq L0074Wq

def L0074W : Fin 6 → PInt := rad2W L0074Cert

theorem L0074W_le : ∀ i, (L0074Cert.wq i).toQ ≤ (L0074W i).toQ := rad2W_le _

theorem L0074W_nonneg : ∀ i, 0 ≤ (L0074Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0074Wq i).toQ := by fin_cases i <;> norm_num [L0074Wq, QR.toQ]
  exact h

theorem L0074Shape : L0074Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0074Hlo : ∀ i, ((L0074Lo i).toQ : ℝ) ≤ ((L0074Cq i).toQ : ℝ) := by
  intro i
  have h : (L0074Lo i).toQ ≤ (L0074Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0074Hhi : ∀ i, ((L0074Cq i).toQ : ℝ) ≤ ((L0074Hi i).toQ : ℝ) := by
  intro i
  have h : (L0074Cq i).toQ ≤ (L0074Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0074Hwlo : ∀ i, ((L0074Cq i).toQ : ℝ) - ((L0074Lo i).toQ : ℝ) ≤ ((L0074Wq i).toQ : ℝ) := by
  intro i
  have h : (L0074Cq i).toQ - (L0074Lo i).toQ ≤ (L0074Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0074Hwhi : ∀ i, ((L0074Hi i).toQ : ℝ) - ((L0074Cq i).toQ : ℝ) ≤ ((L0074Wq i).toQ : ℝ) := by
  intro i
  have h : (L0074Hi i).toQ - (L0074Cq i).toQ ≤ (L0074Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0074Ctx : NLCtx L0074Cert :=
  mkCtx L0074Cert L0074Hlo L0074Hhi L0074Hwlo L0074Hwhi

/-- **The packed terminal accepts `L0074`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0074Term : pCheckTerm L0074W L0074Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0074TermPos : ∀ x ∈ L0074Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0074Ctx) L0074W_le L0074W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0074Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0074Shape pshapes_len)
    L0074Shape hpos hfoldPS L0074Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0074Bank {x : Fin 6 → ℝ} (hx : x ∈ L0074Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0074TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0075 -/

def L0075Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0075Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0075Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0075Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0075Cert : NLICert6 := mkRad2Cert L0075Lo L0075Hi L0075Cq L0075Wq

def L0075W : Fin 6 → PInt := rad2W L0075Cert

theorem L0075W_le : ∀ i, (L0075Cert.wq i).toQ ≤ (L0075W i).toQ := rad2W_le _

theorem L0075W_nonneg : ∀ i, 0 ≤ (L0075Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0075Wq i).toQ := by fin_cases i <;> norm_num [L0075Wq, QR.toQ]
  exact h

theorem L0075Shape : L0075Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0075Hlo : ∀ i, ((L0075Lo i).toQ : ℝ) ≤ ((L0075Cq i).toQ : ℝ) := by
  intro i
  have h : (L0075Lo i).toQ ≤ (L0075Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0075Hhi : ∀ i, ((L0075Cq i).toQ : ℝ) ≤ ((L0075Hi i).toQ : ℝ) := by
  intro i
  have h : (L0075Cq i).toQ ≤ (L0075Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0075Hwlo : ∀ i, ((L0075Cq i).toQ : ℝ) - ((L0075Lo i).toQ : ℝ) ≤ ((L0075Wq i).toQ : ℝ) := by
  intro i
  have h : (L0075Cq i).toQ - (L0075Lo i).toQ ≤ (L0075Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0075Hwhi : ∀ i, ((L0075Hi i).toQ : ℝ) - ((L0075Cq i).toQ : ℝ) ≤ ((L0075Wq i).toQ : ℝ) := by
  intro i
  have h : (L0075Hi i).toQ - (L0075Cq i).toQ ≤ (L0075Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0075Ctx : NLCtx L0075Cert :=
  mkCtx L0075Cert L0075Hlo L0075Hhi L0075Hwlo L0075Hwhi

/-- **The packed terminal accepts `L0075`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0075Term : pCheckTerm L0075W L0075Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0075TermPos : ∀ x ∈ L0075Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0075Ctx) L0075W_le L0075W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0075Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0075Shape pshapes_len)
    L0075Shape hpos hfoldPS L0075Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0075Bank {x : Fin 6 → ℝ} (hx : x ∈ L0075Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0075TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0076 -/

def L0076Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0076Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0076Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0076Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0076Cert : NLICert6 := mkRad2Cert L0076Lo L0076Hi L0076Cq L0076Wq

def L0076W : Fin 6 → PInt := rad2W L0076Cert

theorem L0076W_le : ∀ i, (L0076Cert.wq i).toQ ≤ (L0076W i).toQ := rad2W_le _

theorem L0076W_nonneg : ∀ i, 0 ≤ (L0076Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0076Wq i).toQ := by fin_cases i <;> norm_num [L0076Wq, QR.toQ]
  exact h

theorem L0076Shape : L0076Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0076Hlo : ∀ i, ((L0076Lo i).toQ : ℝ) ≤ ((L0076Cq i).toQ : ℝ) := by
  intro i
  have h : (L0076Lo i).toQ ≤ (L0076Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0076Hhi : ∀ i, ((L0076Cq i).toQ : ℝ) ≤ ((L0076Hi i).toQ : ℝ) := by
  intro i
  have h : (L0076Cq i).toQ ≤ (L0076Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0076Hwlo : ∀ i, ((L0076Cq i).toQ : ℝ) - ((L0076Lo i).toQ : ℝ) ≤ ((L0076Wq i).toQ : ℝ) := by
  intro i
  have h : (L0076Cq i).toQ - (L0076Lo i).toQ ≤ (L0076Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0076Hwhi : ∀ i, ((L0076Hi i).toQ : ℝ) - ((L0076Cq i).toQ : ℝ) ≤ ((L0076Wq i).toQ : ℝ) := by
  intro i
  have h : (L0076Hi i).toQ - (L0076Cq i).toQ ≤ (L0076Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0076Ctx : NLCtx L0076Cert :=
  mkCtx L0076Cert L0076Hlo L0076Hhi L0076Hwlo L0076Hwhi

/-- **The packed terminal accepts `L0076`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0076Term : pCheckTerm L0076W L0076Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0076TermPos : ∀ x ∈ L0076Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0076Ctx) L0076W_le L0076W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0076Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0076Shape pshapes_len)
    L0076Shape hpos hfoldPS L0076Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0076Bank {x : Fin 6 → ℝ} (hx : x ∈ L0076Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0076TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0077 -/

def L0077Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0077Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0077Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0077Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0077Cert : NLICert6 := mkRad2Cert L0077Lo L0077Hi L0077Cq L0077Wq

def L0077W : Fin 6 → PInt := rad2W L0077Cert

theorem L0077W_le : ∀ i, (L0077Cert.wq i).toQ ≤ (L0077W i).toQ := rad2W_le _

theorem L0077W_nonneg : ∀ i, 0 ≤ (L0077Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0077Wq i).toQ := by fin_cases i <;> norm_num [L0077Wq, QR.toQ]
  exact h

theorem L0077Shape : L0077Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0077Hlo : ∀ i, ((L0077Lo i).toQ : ℝ) ≤ ((L0077Cq i).toQ : ℝ) := by
  intro i
  have h : (L0077Lo i).toQ ≤ (L0077Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0077Hhi : ∀ i, ((L0077Cq i).toQ : ℝ) ≤ ((L0077Hi i).toQ : ℝ) := by
  intro i
  have h : (L0077Cq i).toQ ≤ (L0077Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0077Hwlo : ∀ i, ((L0077Cq i).toQ : ℝ) - ((L0077Lo i).toQ : ℝ) ≤ ((L0077Wq i).toQ : ℝ) := by
  intro i
  have h : (L0077Cq i).toQ - (L0077Lo i).toQ ≤ (L0077Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0077Hwhi : ∀ i, ((L0077Hi i).toQ : ℝ) - ((L0077Cq i).toQ : ℝ) ≤ ((L0077Wq i).toQ : ℝ) := by
  intro i
  have h : (L0077Hi i).toQ - (L0077Cq i).toQ ≤ (L0077Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0077Ctx : NLCtx L0077Cert :=
  mkCtx L0077Cert L0077Hlo L0077Hhi L0077Hwlo L0077Hwhi

/-- **The packed terminal accepts `L0077`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0077Term : pCheckTerm L0077W L0077Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0077TermPos : ∀ x ∈ L0077Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0077Ctx) L0077W_le L0077W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0077Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0077Shape pshapes_len)
    L0077Shape hpos hfoldPS L0077Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0077Bank {x : Fin 6 → ℝ} (hx : x ∈ L0077Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0077TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0078 -/

def L0078Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0078Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0078Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0078Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0078Cert : NLICert6 := mkRad2Cert L0078Lo L0078Hi L0078Cq L0078Wq

def L0078W : Fin 6 → PInt := rad2W L0078Cert

theorem L0078W_le : ∀ i, (L0078Cert.wq i).toQ ≤ (L0078W i).toQ := rad2W_le _

theorem L0078W_nonneg : ∀ i, 0 ≤ (L0078Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0078Wq i).toQ := by fin_cases i <;> norm_num [L0078Wq, QR.toQ]
  exact h

theorem L0078Shape : L0078Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0078Hlo : ∀ i, ((L0078Lo i).toQ : ℝ) ≤ ((L0078Cq i).toQ : ℝ) := by
  intro i
  have h : (L0078Lo i).toQ ≤ (L0078Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0078Hhi : ∀ i, ((L0078Cq i).toQ : ℝ) ≤ ((L0078Hi i).toQ : ℝ) := by
  intro i
  have h : (L0078Cq i).toQ ≤ (L0078Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0078Hwlo : ∀ i, ((L0078Cq i).toQ : ℝ) - ((L0078Lo i).toQ : ℝ) ≤ ((L0078Wq i).toQ : ℝ) := by
  intro i
  have h : (L0078Cq i).toQ - (L0078Lo i).toQ ≤ (L0078Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0078Hwhi : ∀ i, ((L0078Hi i).toQ : ℝ) - ((L0078Cq i).toQ : ℝ) ≤ ((L0078Wq i).toQ : ℝ) := by
  intro i
  have h : (L0078Hi i).toQ - (L0078Cq i).toQ ≤ (L0078Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0078Ctx : NLCtx L0078Cert :=
  mkCtx L0078Cert L0078Hlo L0078Hhi L0078Hwlo L0078Hwhi

/-- **The packed terminal accepts `L0078`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0078Term : pCheckTerm L0078W L0078Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0078TermPos : ∀ x ∈ L0078Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0078Ctx) L0078W_le L0078W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0078Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0078Shape pshapes_len)
    L0078Shape hpos hfoldPS L0078Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0078Bank {x : Fin 6 → ℝ} (hx : x ∈ L0078Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0078TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0079 -/

def L0079Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0079Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0079Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0079Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0079Cert : NLICert6 := mkRad2Cert L0079Lo L0079Hi L0079Cq L0079Wq

def L0079W : Fin 6 → PInt := rad2W L0079Cert

theorem L0079W_le : ∀ i, (L0079Cert.wq i).toQ ≤ (L0079W i).toQ := rad2W_le _

theorem L0079W_nonneg : ∀ i, 0 ≤ (L0079Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0079Wq i).toQ := by fin_cases i <;> norm_num [L0079Wq, QR.toQ]
  exact h

theorem L0079Shape : L0079Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0079Hlo : ∀ i, ((L0079Lo i).toQ : ℝ) ≤ ((L0079Cq i).toQ : ℝ) := by
  intro i
  have h : (L0079Lo i).toQ ≤ (L0079Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0079Hhi : ∀ i, ((L0079Cq i).toQ : ℝ) ≤ ((L0079Hi i).toQ : ℝ) := by
  intro i
  have h : (L0079Cq i).toQ ≤ (L0079Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0079Hwlo : ∀ i, ((L0079Cq i).toQ : ℝ) - ((L0079Lo i).toQ : ℝ) ≤ ((L0079Wq i).toQ : ℝ) := by
  intro i
  have h : (L0079Cq i).toQ - (L0079Lo i).toQ ≤ (L0079Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0079Hwhi : ∀ i, ((L0079Hi i).toQ : ℝ) - ((L0079Cq i).toQ : ℝ) ≤ ((L0079Wq i).toQ : ℝ) := by
  intro i
  have h : (L0079Hi i).toQ - (L0079Cq i).toQ ≤ (L0079Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0079Ctx : NLCtx L0079Cert :=
  mkCtx L0079Cert L0079Hlo L0079Hhi L0079Hwlo L0079Hwhi

/-- **The packed terminal accepts `L0079`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0079Term : pCheckTerm L0079W L0079Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0079TermPos : ∀ x ∈ L0079Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0079Ctx) L0079W_le L0079W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0079Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0079Shape pshapes_len)
    L0079Shape hpos hfoldPS L0079Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0079Bank {x : Fin 6 → ℝ} (hx : x ∈ L0079Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0079TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
