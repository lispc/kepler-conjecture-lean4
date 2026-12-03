/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_047 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0752 -/

def L0752Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0752Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0752Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0752Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0752Cert : NLICert6 := mkRad2Cert L0752Lo L0752Hi L0752Cq L0752Wq

def L0752W : Fin 6 → PInt := rad2W L0752Cert

theorem L0752W_le : ∀ i, (L0752Cert.wq i).toQ ≤ (L0752W i).toQ := rad2W_le _

theorem L0752W_nonneg : ∀ i, 0 ≤ (L0752Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0752Wq i).toQ := by fin_cases i <;> norm_num [L0752Wq, QR.toQ]
  exact h

theorem L0752Shape : L0752Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0752Hlo : ∀ i, ((L0752Lo i).toQ : ℝ) ≤ ((L0752Cq i).toQ : ℝ) := by
  intro i
  have h : (L0752Lo i).toQ ≤ (L0752Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0752Hhi : ∀ i, ((L0752Cq i).toQ : ℝ) ≤ ((L0752Hi i).toQ : ℝ) := by
  intro i
  have h : (L0752Cq i).toQ ≤ (L0752Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0752Hwlo : ∀ i, ((L0752Cq i).toQ : ℝ) - ((L0752Lo i).toQ : ℝ) ≤ ((L0752Wq i).toQ : ℝ) := by
  intro i
  have h : (L0752Cq i).toQ - (L0752Lo i).toQ ≤ (L0752Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0752Hwhi : ∀ i, ((L0752Hi i).toQ : ℝ) - ((L0752Cq i).toQ : ℝ) ≤ ((L0752Wq i).toQ : ℝ) := by
  intro i
  have h : (L0752Hi i).toQ - (L0752Cq i).toQ ≤ (L0752Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0752Ctx : NLCtx L0752Cert :=
  mkCtx L0752Cert L0752Hlo L0752Hhi L0752Hwlo L0752Hwhi

/-- **The packed terminal accepts `L0752`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0752Term : pCheckTerm L0752W L0752Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0752TermPos : ∀ x ∈ L0752Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0752Ctx) L0752W_le L0752W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0752Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0752Shape pshapes_len)
    L0752Shape hpos hfoldPS L0752Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0752Bank {x : Fin 6 → ℝ} (hx : x ∈ L0752Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0752TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0753 -/

def L0753Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0753Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0753Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0753Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0753Cert : NLICert6 := mkRad2Cert L0753Lo L0753Hi L0753Cq L0753Wq

def L0753W : Fin 6 → PInt := rad2W L0753Cert

theorem L0753W_le : ∀ i, (L0753Cert.wq i).toQ ≤ (L0753W i).toQ := rad2W_le _

theorem L0753W_nonneg : ∀ i, 0 ≤ (L0753Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0753Wq i).toQ := by fin_cases i <;> norm_num [L0753Wq, QR.toQ]
  exact h

theorem L0753Shape : L0753Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0753Hlo : ∀ i, ((L0753Lo i).toQ : ℝ) ≤ ((L0753Cq i).toQ : ℝ) := by
  intro i
  have h : (L0753Lo i).toQ ≤ (L0753Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0753Hhi : ∀ i, ((L0753Cq i).toQ : ℝ) ≤ ((L0753Hi i).toQ : ℝ) := by
  intro i
  have h : (L0753Cq i).toQ ≤ (L0753Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0753Hwlo : ∀ i, ((L0753Cq i).toQ : ℝ) - ((L0753Lo i).toQ : ℝ) ≤ ((L0753Wq i).toQ : ℝ) := by
  intro i
  have h : (L0753Cq i).toQ - (L0753Lo i).toQ ≤ (L0753Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0753Hwhi : ∀ i, ((L0753Hi i).toQ : ℝ) - ((L0753Cq i).toQ : ℝ) ≤ ((L0753Wq i).toQ : ℝ) := by
  intro i
  have h : (L0753Hi i).toQ - (L0753Cq i).toQ ≤ (L0753Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0753Ctx : NLCtx L0753Cert :=
  mkCtx L0753Cert L0753Hlo L0753Hhi L0753Hwlo L0753Hwhi

/-- **The packed terminal accepts `L0753`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0753Term : pCheckTerm L0753W L0753Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0753TermPos : ∀ x ∈ L0753Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0753Ctx) L0753W_le L0753W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0753Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0753Shape pshapes_len)
    L0753Shape hpos hfoldPS L0753Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0753Bank {x : Fin 6 → ℝ} (hx : x ∈ L0753Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0753TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0754 -/

def L0754Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0754Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0754Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0754Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0754Cert : NLICert6 := mkRad2Cert L0754Lo L0754Hi L0754Cq L0754Wq

def L0754W : Fin 6 → PInt := rad2W L0754Cert

theorem L0754W_le : ∀ i, (L0754Cert.wq i).toQ ≤ (L0754W i).toQ := rad2W_le _

theorem L0754W_nonneg : ∀ i, 0 ≤ (L0754Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0754Wq i).toQ := by fin_cases i <;> norm_num [L0754Wq, QR.toQ]
  exact h

theorem L0754Shape : L0754Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0754Hlo : ∀ i, ((L0754Lo i).toQ : ℝ) ≤ ((L0754Cq i).toQ : ℝ) := by
  intro i
  have h : (L0754Lo i).toQ ≤ (L0754Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0754Hhi : ∀ i, ((L0754Cq i).toQ : ℝ) ≤ ((L0754Hi i).toQ : ℝ) := by
  intro i
  have h : (L0754Cq i).toQ ≤ (L0754Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0754Hwlo : ∀ i, ((L0754Cq i).toQ : ℝ) - ((L0754Lo i).toQ : ℝ) ≤ ((L0754Wq i).toQ : ℝ) := by
  intro i
  have h : (L0754Cq i).toQ - (L0754Lo i).toQ ≤ (L0754Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0754Hwhi : ∀ i, ((L0754Hi i).toQ : ℝ) - ((L0754Cq i).toQ : ℝ) ≤ ((L0754Wq i).toQ : ℝ) := by
  intro i
  have h : (L0754Hi i).toQ - (L0754Cq i).toQ ≤ (L0754Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0754Ctx : NLCtx L0754Cert :=
  mkCtx L0754Cert L0754Hlo L0754Hhi L0754Hwlo L0754Hwhi

/-- **The packed terminal accepts `L0754`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0754Term : pCheckTerm L0754W L0754Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0754TermPos : ∀ x ∈ L0754Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0754Ctx) L0754W_le L0754W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0754Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0754Shape pshapes_len)
    L0754Shape hpos hfoldPS L0754Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0754Bank {x : Fin 6 → ℝ} (hx : x ∈ L0754Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0754TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0755 -/

def L0755Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0755Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0755Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0755Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0755Cert : NLICert6 := mkRad2Cert L0755Lo L0755Hi L0755Cq L0755Wq

def L0755W : Fin 6 → PInt := rad2W L0755Cert

theorem L0755W_le : ∀ i, (L0755Cert.wq i).toQ ≤ (L0755W i).toQ := rad2W_le _

theorem L0755W_nonneg : ∀ i, 0 ≤ (L0755Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0755Wq i).toQ := by fin_cases i <;> norm_num [L0755Wq, QR.toQ]
  exact h

theorem L0755Shape : L0755Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0755Hlo : ∀ i, ((L0755Lo i).toQ : ℝ) ≤ ((L0755Cq i).toQ : ℝ) := by
  intro i
  have h : (L0755Lo i).toQ ≤ (L0755Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0755Hhi : ∀ i, ((L0755Cq i).toQ : ℝ) ≤ ((L0755Hi i).toQ : ℝ) := by
  intro i
  have h : (L0755Cq i).toQ ≤ (L0755Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0755Hwlo : ∀ i, ((L0755Cq i).toQ : ℝ) - ((L0755Lo i).toQ : ℝ) ≤ ((L0755Wq i).toQ : ℝ) := by
  intro i
  have h : (L0755Cq i).toQ - (L0755Lo i).toQ ≤ (L0755Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0755Hwhi : ∀ i, ((L0755Hi i).toQ : ℝ) - ((L0755Cq i).toQ : ℝ) ≤ ((L0755Wq i).toQ : ℝ) := by
  intro i
  have h : (L0755Hi i).toQ - (L0755Cq i).toQ ≤ (L0755Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0755Ctx : NLCtx L0755Cert :=
  mkCtx L0755Cert L0755Hlo L0755Hhi L0755Hwlo L0755Hwhi

/-- **The packed terminal accepts `L0755`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0755Term : pCheckTerm L0755W L0755Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0755TermPos : ∀ x ∈ L0755Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0755Ctx) L0755W_le L0755W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0755Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0755Shape pshapes_len)
    L0755Shape hpos hfoldPS L0755Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0755Bank {x : Fin 6 → ℝ} (hx : x ∈ L0755Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0755TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0756 -/

def L0756Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0756Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0756Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0756Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0756Cert : NLICert6 := mkRad2Cert L0756Lo L0756Hi L0756Cq L0756Wq

def L0756W : Fin 6 → PInt := rad2W L0756Cert

theorem L0756W_le : ∀ i, (L0756Cert.wq i).toQ ≤ (L0756W i).toQ := rad2W_le _

theorem L0756W_nonneg : ∀ i, 0 ≤ (L0756Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0756Wq i).toQ := by fin_cases i <;> norm_num [L0756Wq, QR.toQ]
  exact h

theorem L0756Shape : L0756Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0756Hlo : ∀ i, ((L0756Lo i).toQ : ℝ) ≤ ((L0756Cq i).toQ : ℝ) := by
  intro i
  have h : (L0756Lo i).toQ ≤ (L0756Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0756Hhi : ∀ i, ((L0756Cq i).toQ : ℝ) ≤ ((L0756Hi i).toQ : ℝ) := by
  intro i
  have h : (L0756Cq i).toQ ≤ (L0756Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0756Hwlo : ∀ i, ((L0756Cq i).toQ : ℝ) - ((L0756Lo i).toQ : ℝ) ≤ ((L0756Wq i).toQ : ℝ) := by
  intro i
  have h : (L0756Cq i).toQ - (L0756Lo i).toQ ≤ (L0756Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0756Hwhi : ∀ i, ((L0756Hi i).toQ : ℝ) - ((L0756Cq i).toQ : ℝ) ≤ ((L0756Wq i).toQ : ℝ) := by
  intro i
  have h : (L0756Hi i).toQ - (L0756Cq i).toQ ≤ (L0756Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0756Ctx : NLCtx L0756Cert :=
  mkCtx L0756Cert L0756Hlo L0756Hhi L0756Hwlo L0756Hwhi

/-- **The packed terminal accepts `L0756`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0756Term : pCheckTerm L0756W L0756Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0756TermPos : ∀ x ∈ L0756Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0756Ctx) L0756W_le L0756W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0756Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0756Shape pshapes_len)
    L0756Shape hpos hfoldPS L0756Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0756Bank {x : Fin 6 → ℝ} (hx : x ∈ L0756Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0756TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0757 -/

def L0757Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0757Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0757Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0757Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0757Cert : NLICert6 := mkRad2Cert L0757Lo L0757Hi L0757Cq L0757Wq

def L0757W : Fin 6 → PInt := rad2W L0757Cert

theorem L0757W_le : ∀ i, (L0757Cert.wq i).toQ ≤ (L0757W i).toQ := rad2W_le _

theorem L0757W_nonneg : ∀ i, 0 ≤ (L0757Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0757Wq i).toQ := by fin_cases i <;> norm_num [L0757Wq, QR.toQ]
  exact h

theorem L0757Shape : L0757Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0757Hlo : ∀ i, ((L0757Lo i).toQ : ℝ) ≤ ((L0757Cq i).toQ : ℝ) := by
  intro i
  have h : (L0757Lo i).toQ ≤ (L0757Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0757Hhi : ∀ i, ((L0757Cq i).toQ : ℝ) ≤ ((L0757Hi i).toQ : ℝ) := by
  intro i
  have h : (L0757Cq i).toQ ≤ (L0757Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0757Hwlo : ∀ i, ((L0757Cq i).toQ : ℝ) - ((L0757Lo i).toQ : ℝ) ≤ ((L0757Wq i).toQ : ℝ) := by
  intro i
  have h : (L0757Cq i).toQ - (L0757Lo i).toQ ≤ (L0757Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0757Hwhi : ∀ i, ((L0757Hi i).toQ : ℝ) - ((L0757Cq i).toQ : ℝ) ≤ ((L0757Wq i).toQ : ℝ) := by
  intro i
  have h : (L0757Hi i).toQ - (L0757Cq i).toQ ≤ (L0757Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0757Ctx : NLCtx L0757Cert :=
  mkCtx L0757Cert L0757Hlo L0757Hhi L0757Hwlo L0757Hwhi

/-- **The packed terminal accepts `L0757`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0757Term : pCheckTerm L0757W L0757Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0757TermPos : ∀ x ∈ L0757Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0757Ctx) L0757W_le L0757W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0757Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0757Shape pshapes_len)
    L0757Shape hpos hfoldPS L0757Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0757Bank {x : Fin 6 → ℝ} (hx : x ∈ L0757Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0757TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0758 -/

def L0758Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0758Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0758Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0758Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0758Cert : NLICert6 := mkRad2Cert L0758Lo L0758Hi L0758Cq L0758Wq

def L0758W : Fin 6 → PInt := rad2W L0758Cert

theorem L0758W_le : ∀ i, (L0758Cert.wq i).toQ ≤ (L0758W i).toQ := rad2W_le _

theorem L0758W_nonneg : ∀ i, 0 ≤ (L0758Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0758Wq i).toQ := by fin_cases i <;> norm_num [L0758Wq, QR.toQ]
  exact h

theorem L0758Shape : L0758Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0758Hlo : ∀ i, ((L0758Lo i).toQ : ℝ) ≤ ((L0758Cq i).toQ : ℝ) := by
  intro i
  have h : (L0758Lo i).toQ ≤ (L0758Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0758Hhi : ∀ i, ((L0758Cq i).toQ : ℝ) ≤ ((L0758Hi i).toQ : ℝ) := by
  intro i
  have h : (L0758Cq i).toQ ≤ (L0758Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0758Hwlo : ∀ i, ((L0758Cq i).toQ : ℝ) - ((L0758Lo i).toQ : ℝ) ≤ ((L0758Wq i).toQ : ℝ) := by
  intro i
  have h : (L0758Cq i).toQ - (L0758Lo i).toQ ≤ (L0758Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0758Hwhi : ∀ i, ((L0758Hi i).toQ : ℝ) - ((L0758Cq i).toQ : ℝ) ≤ ((L0758Wq i).toQ : ℝ) := by
  intro i
  have h : (L0758Hi i).toQ - (L0758Cq i).toQ ≤ (L0758Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0758Ctx : NLCtx L0758Cert :=
  mkCtx L0758Cert L0758Hlo L0758Hhi L0758Hwlo L0758Hwhi

/-- **The packed terminal accepts `L0758`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0758Term : pCheckTerm L0758W L0758Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0758TermPos : ∀ x ∈ L0758Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0758Ctx) L0758W_le L0758W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0758Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0758Shape pshapes_len)
    L0758Shape hpos hfoldPS L0758Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0758Bank {x : Fin 6 → ℝ} (hx : x ∈ L0758Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0758TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0759 -/

def L0759Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0759Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0759Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0759Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0759Cert : NLICert6 := mkRad2Cert L0759Lo L0759Hi L0759Cq L0759Wq

def L0759W : Fin 6 → PInt := rad2W L0759Cert

theorem L0759W_le : ∀ i, (L0759Cert.wq i).toQ ≤ (L0759W i).toQ := rad2W_le _

theorem L0759W_nonneg : ∀ i, 0 ≤ (L0759Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0759Wq i).toQ := by fin_cases i <;> norm_num [L0759Wq, QR.toQ]
  exact h

theorem L0759Shape : L0759Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0759Hlo : ∀ i, ((L0759Lo i).toQ : ℝ) ≤ ((L0759Cq i).toQ : ℝ) := by
  intro i
  have h : (L0759Lo i).toQ ≤ (L0759Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0759Hhi : ∀ i, ((L0759Cq i).toQ : ℝ) ≤ ((L0759Hi i).toQ : ℝ) := by
  intro i
  have h : (L0759Cq i).toQ ≤ (L0759Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0759Hwlo : ∀ i, ((L0759Cq i).toQ : ℝ) - ((L0759Lo i).toQ : ℝ) ≤ ((L0759Wq i).toQ : ℝ) := by
  intro i
  have h : (L0759Cq i).toQ - (L0759Lo i).toQ ≤ (L0759Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0759Hwhi : ∀ i, ((L0759Hi i).toQ : ℝ) - ((L0759Cq i).toQ : ℝ) ≤ ((L0759Wq i).toQ : ℝ) := by
  intro i
  have h : (L0759Hi i).toQ - (L0759Cq i).toQ ≤ (L0759Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0759Ctx : NLCtx L0759Cert :=
  mkCtx L0759Cert L0759Hlo L0759Hhi L0759Hwlo L0759Hwhi

/-- **The packed terminal accepts `L0759`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0759Term : pCheckTerm L0759W L0759Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0759TermPos : ∀ x ∈ L0759Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0759Ctx) L0759W_le L0759W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0759Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0759Shape pshapes_len)
    L0759Shape hpos hfoldPS L0759Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0759Bank {x : Fin 6 → ℝ} (hx : x ∈ L0759Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0759TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0760 -/

def L0760Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0760Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0760Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0760Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0760Cert : NLICert6 := mkRad2Cert L0760Lo L0760Hi L0760Cq L0760Wq

def L0760W : Fin 6 → PInt := rad2W L0760Cert

theorem L0760W_le : ∀ i, (L0760Cert.wq i).toQ ≤ (L0760W i).toQ := rad2W_le _

theorem L0760W_nonneg : ∀ i, 0 ≤ (L0760Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0760Wq i).toQ := by fin_cases i <;> norm_num [L0760Wq, QR.toQ]
  exact h

theorem L0760Shape : L0760Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0760Hlo : ∀ i, ((L0760Lo i).toQ : ℝ) ≤ ((L0760Cq i).toQ : ℝ) := by
  intro i
  have h : (L0760Lo i).toQ ≤ (L0760Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0760Hhi : ∀ i, ((L0760Cq i).toQ : ℝ) ≤ ((L0760Hi i).toQ : ℝ) := by
  intro i
  have h : (L0760Cq i).toQ ≤ (L0760Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0760Hwlo : ∀ i, ((L0760Cq i).toQ : ℝ) - ((L0760Lo i).toQ : ℝ) ≤ ((L0760Wq i).toQ : ℝ) := by
  intro i
  have h : (L0760Cq i).toQ - (L0760Lo i).toQ ≤ (L0760Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0760Hwhi : ∀ i, ((L0760Hi i).toQ : ℝ) - ((L0760Cq i).toQ : ℝ) ≤ ((L0760Wq i).toQ : ℝ) := by
  intro i
  have h : (L0760Hi i).toQ - (L0760Cq i).toQ ≤ (L0760Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0760Ctx : NLCtx L0760Cert :=
  mkCtx L0760Cert L0760Hlo L0760Hhi L0760Hwlo L0760Hwhi

/-- **The packed terminal accepts `L0760`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0760Term : pCheckTerm L0760W L0760Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0760TermPos : ∀ x ∈ L0760Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0760Ctx) L0760W_le L0760W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0760Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0760Shape pshapes_len)
    L0760Shape hpos hfoldPS L0760Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0760Bank {x : Fin 6 → ℝ} (hx : x ∈ L0760Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0760TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0761 -/

def L0761Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0761Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0761Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0761Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0761Cert : NLICert6 := mkRad2Cert L0761Lo L0761Hi L0761Cq L0761Wq

def L0761W : Fin 6 → PInt := rad2W L0761Cert

theorem L0761W_le : ∀ i, (L0761Cert.wq i).toQ ≤ (L0761W i).toQ := rad2W_le _

theorem L0761W_nonneg : ∀ i, 0 ≤ (L0761Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0761Wq i).toQ := by fin_cases i <;> norm_num [L0761Wq, QR.toQ]
  exact h

theorem L0761Shape : L0761Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0761Hlo : ∀ i, ((L0761Lo i).toQ : ℝ) ≤ ((L0761Cq i).toQ : ℝ) := by
  intro i
  have h : (L0761Lo i).toQ ≤ (L0761Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0761Hhi : ∀ i, ((L0761Cq i).toQ : ℝ) ≤ ((L0761Hi i).toQ : ℝ) := by
  intro i
  have h : (L0761Cq i).toQ ≤ (L0761Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0761Hwlo : ∀ i, ((L0761Cq i).toQ : ℝ) - ((L0761Lo i).toQ : ℝ) ≤ ((L0761Wq i).toQ : ℝ) := by
  intro i
  have h : (L0761Cq i).toQ - (L0761Lo i).toQ ≤ (L0761Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0761Hwhi : ∀ i, ((L0761Hi i).toQ : ℝ) - ((L0761Cq i).toQ : ℝ) ≤ ((L0761Wq i).toQ : ℝ) := by
  intro i
  have h : (L0761Hi i).toQ - (L0761Cq i).toQ ≤ (L0761Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0761Ctx : NLCtx L0761Cert :=
  mkCtx L0761Cert L0761Hlo L0761Hhi L0761Hwlo L0761Hwhi

/-- **The packed terminal accepts `L0761`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0761Term : pCheckTerm L0761W L0761Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0761TermPos : ∀ x ∈ L0761Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0761Ctx) L0761W_le L0761W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0761Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0761Shape pshapes_len)
    L0761Shape hpos hfoldPS L0761Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0761Bank {x : Fin 6 → ℝ} (hx : x ∈ L0761Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0761TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0762 -/

def L0762Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0762Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0762Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0762Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0762Cert : NLICert6 := mkRad2Cert L0762Lo L0762Hi L0762Cq L0762Wq

def L0762W : Fin 6 → PInt := rad2W L0762Cert

theorem L0762W_le : ∀ i, (L0762Cert.wq i).toQ ≤ (L0762W i).toQ := rad2W_le _

theorem L0762W_nonneg : ∀ i, 0 ≤ (L0762Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0762Wq i).toQ := by fin_cases i <;> norm_num [L0762Wq, QR.toQ]
  exact h

theorem L0762Shape : L0762Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0762Hlo : ∀ i, ((L0762Lo i).toQ : ℝ) ≤ ((L0762Cq i).toQ : ℝ) := by
  intro i
  have h : (L0762Lo i).toQ ≤ (L0762Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0762Hhi : ∀ i, ((L0762Cq i).toQ : ℝ) ≤ ((L0762Hi i).toQ : ℝ) := by
  intro i
  have h : (L0762Cq i).toQ ≤ (L0762Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0762Hwlo : ∀ i, ((L0762Cq i).toQ : ℝ) - ((L0762Lo i).toQ : ℝ) ≤ ((L0762Wq i).toQ : ℝ) := by
  intro i
  have h : (L0762Cq i).toQ - (L0762Lo i).toQ ≤ (L0762Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0762Hwhi : ∀ i, ((L0762Hi i).toQ : ℝ) - ((L0762Cq i).toQ : ℝ) ≤ ((L0762Wq i).toQ : ℝ) := by
  intro i
  have h : (L0762Hi i).toQ - (L0762Cq i).toQ ≤ (L0762Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0762Ctx : NLCtx L0762Cert :=
  mkCtx L0762Cert L0762Hlo L0762Hhi L0762Hwlo L0762Hwhi

/-- **The packed terminal accepts `L0762`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0762Term : pCheckTerm L0762W L0762Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0762TermPos : ∀ x ∈ L0762Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0762Ctx) L0762W_le L0762W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0762Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0762Shape pshapes_len)
    L0762Shape hpos hfoldPS L0762Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0762Bank {x : Fin 6 → ℝ} (hx : x ∈ L0762Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0762TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0763 -/

def L0763Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0763Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0763Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0763Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0763Cert : NLICert6 := mkRad2Cert L0763Lo L0763Hi L0763Cq L0763Wq

def L0763W : Fin 6 → PInt := rad2W L0763Cert

theorem L0763W_le : ∀ i, (L0763Cert.wq i).toQ ≤ (L0763W i).toQ := rad2W_le _

theorem L0763W_nonneg : ∀ i, 0 ≤ (L0763Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0763Wq i).toQ := by fin_cases i <;> norm_num [L0763Wq, QR.toQ]
  exact h

theorem L0763Shape : L0763Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0763Hlo : ∀ i, ((L0763Lo i).toQ : ℝ) ≤ ((L0763Cq i).toQ : ℝ) := by
  intro i
  have h : (L0763Lo i).toQ ≤ (L0763Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0763Hhi : ∀ i, ((L0763Cq i).toQ : ℝ) ≤ ((L0763Hi i).toQ : ℝ) := by
  intro i
  have h : (L0763Cq i).toQ ≤ (L0763Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0763Hwlo : ∀ i, ((L0763Cq i).toQ : ℝ) - ((L0763Lo i).toQ : ℝ) ≤ ((L0763Wq i).toQ : ℝ) := by
  intro i
  have h : (L0763Cq i).toQ - (L0763Lo i).toQ ≤ (L0763Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0763Hwhi : ∀ i, ((L0763Hi i).toQ : ℝ) - ((L0763Cq i).toQ : ℝ) ≤ ((L0763Wq i).toQ : ℝ) := by
  intro i
  have h : (L0763Hi i).toQ - (L0763Cq i).toQ ≤ (L0763Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0763Ctx : NLCtx L0763Cert :=
  mkCtx L0763Cert L0763Hlo L0763Hhi L0763Hwlo L0763Hwhi

/-- **The packed terminal accepts `L0763`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0763Term : pCheckTerm L0763W L0763Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0763TermPos : ∀ x ∈ L0763Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0763Ctx) L0763W_le L0763W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0763Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0763Shape pshapes_len)
    L0763Shape hpos hfoldPS L0763Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0763Bank {x : Fin 6 → ℝ} (hx : x ∈ L0763Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0763TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0764 -/

def L0764Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0764Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0764Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0764Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0764Cert : NLICert6 := mkRad2Cert L0764Lo L0764Hi L0764Cq L0764Wq

def L0764W : Fin 6 → PInt := rad2W L0764Cert

theorem L0764W_le : ∀ i, (L0764Cert.wq i).toQ ≤ (L0764W i).toQ := rad2W_le _

theorem L0764W_nonneg : ∀ i, 0 ≤ (L0764Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0764Wq i).toQ := by fin_cases i <;> norm_num [L0764Wq, QR.toQ]
  exact h

theorem L0764Shape : L0764Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0764Hlo : ∀ i, ((L0764Lo i).toQ : ℝ) ≤ ((L0764Cq i).toQ : ℝ) := by
  intro i
  have h : (L0764Lo i).toQ ≤ (L0764Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0764Hhi : ∀ i, ((L0764Cq i).toQ : ℝ) ≤ ((L0764Hi i).toQ : ℝ) := by
  intro i
  have h : (L0764Cq i).toQ ≤ (L0764Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0764Hwlo : ∀ i, ((L0764Cq i).toQ : ℝ) - ((L0764Lo i).toQ : ℝ) ≤ ((L0764Wq i).toQ : ℝ) := by
  intro i
  have h : (L0764Cq i).toQ - (L0764Lo i).toQ ≤ (L0764Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0764Hwhi : ∀ i, ((L0764Hi i).toQ : ℝ) - ((L0764Cq i).toQ : ℝ) ≤ ((L0764Wq i).toQ : ℝ) := by
  intro i
  have h : (L0764Hi i).toQ - (L0764Cq i).toQ ≤ (L0764Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0764Ctx : NLCtx L0764Cert :=
  mkCtx L0764Cert L0764Hlo L0764Hhi L0764Hwlo L0764Hwhi

/-- **The packed terminal accepts `L0764`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0764Term : pCheckTerm L0764W L0764Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0764TermPos : ∀ x ∈ L0764Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0764Ctx) L0764W_le L0764W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0764Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0764Shape pshapes_len)
    L0764Shape hpos hfoldPS L0764Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0764Bank {x : Fin 6 → ℝ} (hx : x ∈ L0764Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0764TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0765 -/

def L0765Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0765Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0765Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0765Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0765Cert : NLICert6 := mkRad2Cert L0765Lo L0765Hi L0765Cq L0765Wq

def L0765W : Fin 6 → PInt := rad2W L0765Cert

theorem L0765W_le : ∀ i, (L0765Cert.wq i).toQ ≤ (L0765W i).toQ := rad2W_le _

theorem L0765W_nonneg : ∀ i, 0 ≤ (L0765Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0765Wq i).toQ := by fin_cases i <;> norm_num [L0765Wq, QR.toQ]
  exact h

theorem L0765Shape : L0765Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0765Hlo : ∀ i, ((L0765Lo i).toQ : ℝ) ≤ ((L0765Cq i).toQ : ℝ) := by
  intro i
  have h : (L0765Lo i).toQ ≤ (L0765Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0765Hhi : ∀ i, ((L0765Cq i).toQ : ℝ) ≤ ((L0765Hi i).toQ : ℝ) := by
  intro i
  have h : (L0765Cq i).toQ ≤ (L0765Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0765Hwlo : ∀ i, ((L0765Cq i).toQ : ℝ) - ((L0765Lo i).toQ : ℝ) ≤ ((L0765Wq i).toQ : ℝ) := by
  intro i
  have h : (L0765Cq i).toQ - (L0765Lo i).toQ ≤ (L0765Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0765Hwhi : ∀ i, ((L0765Hi i).toQ : ℝ) - ((L0765Cq i).toQ : ℝ) ≤ ((L0765Wq i).toQ : ℝ) := by
  intro i
  have h : (L0765Hi i).toQ - (L0765Cq i).toQ ≤ (L0765Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0765Ctx : NLCtx L0765Cert :=
  mkCtx L0765Cert L0765Hlo L0765Hhi L0765Hwlo L0765Hwhi

/-- **The packed terminal accepts `L0765`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0765Term : pCheckTerm L0765W L0765Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0765TermPos : ∀ x ∈ L0765Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0765Ctx) L0765W_le L0765W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0765Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0765Shape pshapes_len)
    L0765Shape hpos hfoldPS L0765Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0765Bank {x : Fin 6 → ℝ} (hx : x ∈ L0765Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0765TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0766 -/

def L0766Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0766Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0766Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0766Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0766Cert : NLICert6 := mkRad2Cert L0766Lo L0766Hi L0766Cq L0766Wq

def L0766W : Fin 6 → PInt := rad2W L0766Cert

theorem L0766W_le : ∀ i, (L0766Cert.wq i).toQ ≤ (L0766W i).toQ := rad2W_le _

theorem L0766W_nonneg : ∀ i, 0 ≤ (L0766Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0766Wq i).toQ := by fin_cases i <;> norm_num [L0766Wq, QR.toQ]
  exact h

theorem L0766Shape : L0766Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0766Hlo : ∀ i, ((L0766Lo i).toQ : ℝ) ≤ ((L0766Cq i).toQ : ℝ) := by
  intro i
  have h : (L0766Lo i).toQ ≤ (L0766Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0766Hhi : ∀ i, ((L0766Cq i).toQ : ℝ) ≤ ((L0766Hi i).toQ : ℝ) := by
  intro i
  have h : (L0766Cq i).toQ ≤ (L0766Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0766Hwlo : ∀ i, ((L0766Cq i).toQ : ℝ) - ((L0766Lo i).toQ : ℝ) ≤ ((L0766Wq i).toQ : ℝ) := by
  intro i
  have h : (L0766Cq i).toQ - (L0766Lo i).toQ ≤ (L0766Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0766Hwhi : ∀ i, ((L0766Hi i).toQ : ℝ) - ((L0766Cq i).toQ : ℝ) ≤ ((L0766Wq i).toQ : ℝ) := by
  intro i
  have h : (L0766Hi i).toQ - (L0766Cq i).toQ ≤ (L0766Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0766Ctx : NLCtx L0766Cert :=
  mkCtx L0766Cert L0766Hlo L0766Hhi L0766Hwlo L0766Hwhi

/-- **The packed terminal accepts `L0766`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0766Term : pCheckTerm L0766W L0766Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0766TermPos : ∀ x ∈ L0766Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0766Ctx) L0766W_le L0766W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0766Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0766Shape pshapes_len)
    L0766Shape hpos hfoldPS L0766Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0766Bank {x : Fin 6 → ℝ} (hx : x ∈ L0766Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0766TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0767 -/

def L0767Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0767Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0767Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0767Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0767Cert : NLICert6 := mkRad2Cert L0767Lo L0767Hi L0767Cq L0767Wq

def L0767W : Fin 6 → PInt := rad2W L0767Cert

theorem L0767W_le : ∀ i, (L0767Cert.wq i).toQ ≤ (L0767W i).toQ := rad2W_le _

theorem L0767W_nonneg : ∀ i, 0 ≤ (L0767Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0767Wq i).toQ := by fin_cases i <;> norm_num [L0767Wq, QR.toQ]
  exact h

theorem L0767Shape : L0767Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0767Hlo : ∀ i, ((L0767Lo i).toQ : ℝ) ≤ ((L0767Cq i).toQ : ℝ) := by
  intro i
  have h : (L0767Lo i).toQ ≤ (L0767Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0767Hhi : ∀ i, ((L0767Cq i).toQ : ℝ) ≤ ((L0767Hi i).toQ : ℝ) := by
  intro i
  have h : (L0767Cq i).toQ ≤ (L0767Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0767Hwlo : ∀ i, ((L0767Cq i).toQ : ℝ) - ((L0767Lo i).toQ : ℝ) ≤ ((L0767Wq i).toQ : ℝ) := by
  intro i
  have h : (L0767Cq i).toQ - (L0767Lo i).toQ ≤ (L0767Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0767Hwhi : ∀ i, ((L0767Hi i).toQ : ℝ) - ((L0767Cq i).toQ : ℝ) ≤ ((L0767Wq i).toQ : ℝ) := by
  intro i
  have h : (L0767Hi i).toQ - (L0767Cq i).toQ ≤ (L0767Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0767Ctx : NLCtx L0767Cert :=
  mkCtx L0767Cert L0767Hlo L0767Hhi L0767Hwlo L0767Hwhi

/-- **The packed terminal accepts `L0767`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0767Term : pCheckTerm L0767W L0767Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0767TermPos : ∀ x ∈ L0767Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0767Ctx) L0767W_le L0767W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0767Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0767Shape pshapes_len)
    L0767Shape hpos hfoldPS L0767Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0767Bank {x : Fin 6 → ℝ} (hx : x ∈ L0767Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0767TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
