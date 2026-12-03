/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_172 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2752 -/

def L2752Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2752Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2752Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2752Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2752Cert : NLICert6 := mkRad2Cert L2752Lo L2752Hi L2752Cq L2752Wq

def L2752W : Fin 6 → PInt := rad2W L2752Cert

theorem L2752W_le : ∀ i, (L2752Cert.wq i).toQ ≤ (L2752W i).toQ := rad2W_le _

theorem L2752W_nonneg : ∀ i, 0 ≤ (L2752Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2752Wq i).toQ := by fin_cases i <;> norm_num [L2752Wq, QR.toQ]
  exact h

theorem L2752Shape : L2752Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2752Hlo : ∀ i, ((L2752Lo i).toQ : ℝ) ≤ ((L2752Cq i).toQ : ℝ) := by
  intro i
  have h : (L2752Lo i).toQ ≤ (L2752Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2752Hhi : ∀ i, ((L2752Cq i).toQ : ℝ) ≤ ((L2752Hi i).toQ : ℝ) := by
  intro i
  have h : (L2752Cq i).toQ ≤ (L2752Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2752Hwlo : ∀ i, ((L2752Cq i).toQ : ℝ) - ((L2752Lo i).toQ : ℝ) ≤ ((L2752Wq i).toQ : ℝ) := by
  intro i
  have h : (L2752Cq i).toQ - (L2752Lo i).toQ ≤ (L2752Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2752Hwhi : ∀ i, ((L2752Hi i).toQ : ℝ) - ((L2752Cq i).toQ : ℝ) ≤ ((L2752Wq i).toQ : ℝ) := by
  intro i
  have h : (L2752Hi i).toQ - (L2752Cq i).toQ ≤ (L2752Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2752Ctx : NLCtx L2752Cert :=
  mkCtx L2752Cert L2752Hlo L2752Hhi L2752Hwlo L2752Hwhi

/-- **The packed terminal accepts `L2752`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2752Term : pCheckTerm L2752W L2752Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2752TermPos : ∀ x ∈ L2752Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2752Ctx) L2752W_le L2752W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2752Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2752Shape pshapes_len)
    L2752Shape hpos hfoldPS L2752Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2752Bank {x : Fin 6 → ℝ} (hx : x ∈ L2752Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2752TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2753 -/

def L2753Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2753Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2753Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2753Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2753Cert : NLICert6 := mkRad2Cert L2753Lo L2753Hi L2753Cq L2753Wq

def L2753W : Fin 6 → PInt := rad2W L2753Cert

theorem L2753W_le : ∀ i, (L2753Cert.wq i).toQ ≤ (L2753W i).toQ := rad2W_le _

theorem L2753W_nonneg : ∀ i, 0 ≤ (L2753Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2753Wq i).toQ := by fin_cases i <;> norm_num [L2753Wq, QR.toQ]
  exact h

theorem L2753Shape : L2753Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2753Hlo : ∀ i, ((L2753Lo i).toQ : ℝ) ≤ ((L2753Cq i).toQ : ℝ) := by
  intro i
  have h : (L2753Lo i).toQ ≤ (L2753Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2753Hhi : ∀ i, ((L2753Cq i).toQ : ℝ) ≤ ((L2753Hi i).toQ : ℝ) := by
  intro i
  have h : (L2753Cq i).toQ ≤ (L2753Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2753Hwlo : ∀ i, ((L2753Cq i).toQ : ℝ) - ((L2753Lo i).toQ : ℝ) ≤ ((L2753Wq i).toQ : ℝ) := by
  intro i
  have h : (L2753Cq i).toQ - (L2753Lo i).toQ ≤ (L2753Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2753Hwhi : ∀ i, ((L2753Hi i).toQ : ℝ) - ((L2753Cq i).toQ : ℝ) ≤ ((L2753Wq i).toQ : ℝ) := by
  intro i
  have h : (L2753Hi i).toQ - (L2753Cq i).toQ ≤ (L2753Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2753Ctx : NLCtx L2753Cert :=
  mkCtx L2753Cert L2753Hlo L2753Hhi L2753Hwlo L2753Hwhi

/-- **The packed terminal accepts `L2753`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2753Term : pCheckTerm L2753W L2753Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2753TermPos : ∀ x ∈ L2753Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2753Ctx) L2753W_le L2753W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2753Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2753Shape pshapes_len)
    L2753Shape hpos hfoldPS L2753Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2753Bank {x : Fin 6 → ℝ} (hx : x ∈ L2753Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2753TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2754 -/

def L2754Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2754Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2754Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2754Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2754Cert : NLICert6 := mkRad2Cert L2754Lo L2754Hi L2754Cq L2754Wq

def L2754W : Fin 6 → PInt := rad2W L2754Cert

theorem L2754W_le : ∀ i, (L2754Cert.wq i).toQ ≤ (L2754W i).toQ := rad2W_le _

theorem L2754W_nonneg : ∀ i, 0 ≤ (L2754Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2754Wq i).toQ := by fin_cases i <;> norm_num [L2754Wq, QR.toQ]
  exact h

theorem L2754Shape : L2754Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2754Hlo : ∀ i, ((L2754Lo i).toQ : ℝ) ≤ ((L2754Cq i).toQ : ℝ) := by
  intro i
  have h : (L2754Lo i).toQ ≤ (L2754Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2754Hhi : ∀ i, ((L2754Cq i).toQ : ℝ) ≤ ((L2754Hi i).toQ : ℝ) := by
  intro i
  have h : (L2754Cq i).toQ ≤ (L2754Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2754Hwlo : ∀ i, ((L2754Cq i).toQ : ℝ) - ((L2754Lo i).toQ : ℝ) ≤ ((L2754Wq i).toQ : ℝ) := by
  intro i
  have h : (L2754Cq i).toQ - (L2754Lo i).toQ ≤ (L2754Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2754Hwhi : ∀ i, ((L2754Hi i).toQ : ℝ) - ((L2754Cq i).toQ : ℝ) ≤ ((L2754Wq i).toQ : ℝ) := by
  intro i
  have h : (L2754Hi i).toQ - (L2754Cq i).toQ ≤ (L2754Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2754Ctx : NLCtx L2754Cert :=
  mkCtx L2754Cert L2754Hlo L2754Hhi L2754Hwlo L2754Hwhi

/-- **The packed terminal accepts `L2754`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2754Term : pCheckTerm L2754W L2754Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2754TermPos : ∀ x ∈ L2754Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2754Ctx) L2754W_le L2754W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2754Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2754Shape pshapes_len)
    L2754Shape hpos hfoldPS L2754Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2754Bank {x : Fin 6 → ℝ} (hx : x ∈ L2754Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2754TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2755 -/

def L2755Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2755Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2755Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2755Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2755Cert : NLICert6 := mkRad2Cert L2755Lo L2755Hi L2755Cq L2755Wq

def L2755W : Fin 6 → PInt := rad2W L2755Cert

theorem L2755W_le : ∀ i, (L2755Cert.wq i).toQ ≤ (L2755W i).toQ := rad2W_le _

theorem L2755W_nonneg : ∀ i, 0 ≤ (L2755Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2755Wq i).toQ := by fin_cases i <;> norm_num [L2755Wq, QR.toQ]
  exact h

theorem L2755Shape : L2755Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2755Hlo : ∀ i, ((L2755Lo i).toQ : ℝ) ≤ ((L2755Cq i).toQ : ℝ) := by
  intro i
  have h : (L2755Lo i).toQ ≤ (L2755Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2755Hhi : ∀ i, ((L2755Cq i).toQ : ℝ) ≤ ((L2755Hi i).toQ : ℝ) := by
  intro i
  have h : (L2755Cq i).toQ ≤ (L2755Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2755Hwlo : ∀ i, ((L2755Cq i).toQ : ℝ) - ((L2755Lo i).toQ : ℝ) ≤ ((L2755Wq i).toQ : ℝ) := by
  intro i
  have h : (L2755Cq i).toQ - (L2755Lo i).toQ ≤ (L2755Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2755Hwhi : ∀ i, ((L2755Hi i).toQ : ℝ) - ((L2755Cq i).toQ : ℝ) ≤ ((L2755Wq i).toQ : ℝ) := by
  intro i
  have h : (L2755Hi i).toQ - (L2755Cq i).toQ ≤ (L2755Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2755Ctx : NLCtx L2755Cert :=
  mkCtx L2755Cert L2755Hlo L2755Hhi L2755Hwlo L2755Hwhi

/-- **The packed terminal accepts `L2755`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2755Term : pCheckTerm L2755W L2755Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2755TermPos : ∀ x ∈ L2755Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2755Ctx) L2755W_le L2755W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2755Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2755Shape pshapes_len)
    L2755Shape hpos hfoldPS L2755Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2755Bank {x : Fin 6 → ℝ} (hx : x ∈ L2755Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2755TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2756 -/

def L2756Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2756Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2756Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2756Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2756Cert : NLICert6 := mkRad2Cert L2756Lo L2756Hi L2756Cq L2756Wq

def L2756W : Fin 6 → PInt := rad2W L2756Cert

theorem L2756W_le : ∀ i, (L2756Cert.wq i).toQ ≤ (L2756W i).toQ := rad2W_le _

theorem L2756W_nonneg : ∀ i, 0 ≤ (L2756Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2756Wq i).toQ := by fin_cases i <;> norm_num [L2756Wq, QR.toQ]
  exact h

theorem L2756Shape : L2756Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2756Hlo : ∀ i, ((L2756Lo i).toQ : ℝ) ≤ ((L2756Cq i).toQ : ℝ) := by
  intro i
  have h : (L2756Lo i).toQ ≤ (L2756Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2756Hhi : ∀ i, ((L2756Cq i).toQ : ℝ) ≤ ((L2756Hi i).toQ : ℝ) := by
  intro i
  have h : (L2756Cq i).toQ ≤ (L2756Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2756Hwlo : ∀ i, ((L2756Cq i).toQ : ℝ) - ((L2756Lo i).toQ : ℝ) ≤ ((L2756Wq i).toQ : ℝ) := by
  intro i
  have h : (L2756Cq i).toQ - (L2756Lo i).toQ ≤ (L2756Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2756Hwhi : ∀ i, ((L2756Hi i).toQ : ℝ) - ((L2756Cq i).toQ : ℝ) ≤ ((L2756Wq i).toQ : ℝ) := by
  intro i
  have h : (L2756Hi i).toQ - (L2756Cq i).toQ ≤ (L2756Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2756Ctx : NLCtx L2756Cert :=
  mkCtx L2756Cert L2756Hlo L2756Hhi L2756Hwlo L2756Hwhi

/-- **The packed terminal accepts `L2756`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2756Term : pCheckTerm L2756W L2756Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2756TermPos : ∀ x ∈ L2756Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2756Ctx) L2756W_le L2756W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2756Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2756Shape pshapes_len)
    L2756Shape hpos hfoldPS L2756Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2756Bank {x : Fin 6 → ℝ} (hx : x ∈ L2756Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2756TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2757 -/

def L2757Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2757Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2757Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2757Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2757Cert : NLICert6 := mkRad2Cert L2757Lo L2757Hi L2757Cq L2757Wq

def L2757W : Fin 6 → PInt := rad2W L2757Cert

theorem L2757W_le : ∀ i, (L2757Cert.wq i).toQ ≤ (L2757W i).toQ := rad2W_le _

theorem L2757W_nonneg : ∀ i, 0 ≤ (L2757Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2757Wq i).toQ := by fin_cases i <;> norm_num [L2757Wq, QR.toQ]
  exact h

theorem L2757Shape : L2757Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2757Hlo : ∀ i, ((L2757Lo i).toQ : ℝ) ≤ ((L2757Cq i).toQ : ℝ) := by
  intro i
  have h : (L2757Lo i).toQ ≤ (L2757Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2757Hhi : ∀ i, ((L2757Cq i).toQ : ℝ) ≤ ((L2757Hi i).toQ : ℝ) := by
  intro i
  have h : (L2757Cq i).toQ ≤ (L2757Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2757Hwlo : ∀ i, ((L2757Cq i).toQ : ℝ) - ((L2757Lo i).toQ : ℝ) ≤ ((L2757Wq i).toQ : ℝ) := by
  intro i
  have h : (L2757Cq i).toQ - (L2757Lo i).toQ ≤ (L2757Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2757Hwhi : ∀ i, ((L2757Hi i).toQ : ℝ) - ((L2757Cq i).toQ : ℝ) ≤ ((L2757Wq i).toQ : ℝ) := by
  intro i
  have h : (L2757Hi i).toQ - (L2757Cq i).toQ ≤ (L2757Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2757Ctx : NLCtx L2757Cert :=
  mkCtx L2757Cert L2757Hlo L2757Hhi L2757Hwlo L2757Hwhi

/-- **The packed terminal accepts `L2757`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2757Term : pCheckTerm L2757W L2757Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2757TermPos : ∀ x ∈ L2757Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2757Ctx) L2757W_le L2757W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2757Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2757Shape pshapes_len)
    L2757Shape hpos hfoldPS L2757Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2757Bank {x : Fin 6 → ℝ} (hx : x ∈ L2757Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2757TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2758 -/

def L2758Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2758Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2758Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2758Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2758Cert : NLICert6 := mkRad2Cert L2758Lo L2758Hi L2758Cq L2758Wq

def L2758W : Fin 6 → PInt := rad2W L2758Cert

theorem L2758W_le : ∀ i, (L2758Cert.wq i).toQ ≤ (L2758W i).toQ := rad2W_le _

theorem L2758W_nonneg : ∀ i, 0 ≤ (L2758Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2758Wq i).toQ := by fin_cases i <;> norm_num [L2758Wq, QR.toQ]
  exact h

theorem L2758Shape : L2758Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2758Hlo : ∀ i, ((L2758Lo i).toQ : ℝ) ≤ ((L2758Cq i).toQ : ℝ) := by
  intro i
  have h : (L2758Lo i).toQ ≤ (L2758Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2758Hhi : ∀ i, ((L2758Cq i).toQ : ℝ) ≤ ((L2758Hi i).toQ : ℝ) := by
  intro i
  have h : (L2758Cq i).toQ ≤ (L2758Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2758Hwlo : ∀ i, ((L2758Cq i).toQ : ℝ) - ((L2758Lo i).toQ : ℝ) ≤ ((L2758Wq i).toQ : ℝ) := by
  intro i
  have h : (L2758Cq i).toQ - (L2758Lo i).toQ ≤ (L2758Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2758Hwhi : ∀ i, ((L2758Hi i).toQ : ℝ) - ((L2758Cq i).toQ : ℝ) ≤ ((L2758Wq i).toQ : ℝ) := by
  intro i
  have h : (L2758Hi i).toQ - (L2758Cq i).toQ ≤ (L2758Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2758Ctx : NLCtx L2758Cert :=
  mkCtx L2758Cert L2758Hlo L2758Hhi L2758Hwlo L2758Hwhi

/-- **The packed terminal accepts `L2758`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2758Term : pCheckTerm L2758W L2758Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2758TermPos : ∀ x ∈ L2758Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2758Ctx) L2758W_le L2758W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2758Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2758Shape pshapes_len)
    L2758Shape hpos hfoldPS L2758Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2758Bank {x : Fin 6 → ℝ} (hx : x ∈ L2758Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2758TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2759 -/

def L2759Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2759Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2759Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2759Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2759Cert : NLICert6 := mkRad2Cert L2759Lo L2759Hi L2759Cq L2759Wq

def L2759W : Fin 6 → PInt := rad2W L2759Cert

theorem L2759W_le : ∀ i, (L2759Cert.wq i).toQ ≤ (L2759W i).toQ := rad2W_le _

theorem L2759W_nonneg : ∀ i, 0 ≤ (L2759Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2759Wq i).toQ := by fin_cases i <;> norm_num [L2759Wq, QR.toQ]
  exact h

theorem L2759Shape : L2759Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2759Hlo : ∀ i, ((L2759Lo i).toQ : ℝ) ≤ ((L2759Cq i).toQ : ℝ) := by
  intro i
  have h : (L2759Lo i).toQ ≤ (L2759Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2759Hhi : ∀ i, ((L2759Cq i).toQ : ℝ) ≤ ((L2759Hi i).toQ : ℝ) := by
  intro i
  have h : (L2759Cq i).toQ ≤ (L2759Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2759Hwlo : ∀ i, ((L2759Cq i).toQ : ℝ) - ((L2759Lo i).toQ : ℝ) ≤ ((L2759Wq i).toQ : ℝ) := by
  intro i
  have h : (L2759Cq i).toQ - (L2759Lo i).toQ ≤ (L2759Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2759Hwhi : ∀ i, ((L2759Hi i).toQ : ℝ) - ((L2759Cq i).toQ : ℝ) ≤ ((L2759Wq i).toQ : ℝ) := by
  intro i
  have h : (L2759Hi i).toQ - (L2759Cq i).toQ ≤ (L2759Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2759Ctx : NLCtx L2759Cert :=
  mkCtx L2759Cert L2759Hlo L2759Hhi L2759Hwlo L2759Hwhi

/-- **The packed terminal accepts `L2759`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2759Term : pCheckTerm L2759W L2759Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2759TermPos : ∀ x ∈ L2759Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2759Ctx) L2759W_le L2759W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2759Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2759Shape pshapes_len)
    L2759Shape hpos hfoldPS L2759Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2759Bank {x : Fin 6 → ℝ} (hx : x ∈ L2759Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2759TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2760 -/

def L2760Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2760Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2760Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2760Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2760Cert : NLICert6 := mkRad2Cert L2760Lo L2760Hi L2760Cq L2760Wq

def L2760W : Fin 6 → PInt := rad2W L2760Cert

theorem L2760W_le : ∀ i, (L2760Cert.wq i).toQ ≤ (L2760W i).toQ := rad2W_le _

theorem L2760W_nonneg : ∀ i, 0 ≤ (L2760Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2760Wq i).toQ := by fin_cases i <;> norm_num [L2760Wq, QR.toQ]
  exact h

theorem L2760Shape : L2760Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2760Hlo : ∀ i, ((L2760Lo i).toQ : ℝ) ≤ ((L2760Cq i).toQ : ℝ) := by
  intro i
  have h : (L2760Lo i).toQ ≤ (L2760Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2760Hhi : ∀ i, ((L2760Cq i).toQ : ℝ) ≤ ((L2760Hi i).toQ : ℝ) := by
  intro i
  have h : (L2760Cq i).toQ ≤ (L2760Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2760Hwlo : ∀ i, ((L2760Cq i).toQ : ℝ) - ((L2760Lo i).toQ : ℝ) ≤ ((L2760Wq i).toQ : ℝ) := by
  intro i
  have h : (L2760Cq i).toQ - (L2760Lo i).toQ ≤ (L2760Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2760Hwhi : ∀ i, ((L2760Hi i).toQ : ℝ) - ((L2760Cq i).toQ : ℝ) ≤ ((L2760Wq i).toQ : ℝ) := by
  intro i
  have h : (L2760Hi i).toQ - (L2760Cq i).toQ ≤ (L2760Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2760Ctx : NLCtx L2760Cert :=
  mkCtx L2760Cert L2760Hlo L2760Hhi L2760Hwlo L2760Hwhi

/-- **The packed terminal accepts `L2760`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2760Term : pCheckTerm L2760W L2760Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2760TermPos : ∀ x ∈ L2760Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2760Ctx) L2760W_le L2760W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2760Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2760Shape pshapes_len)
    L2760Shape hpos hfoldPS L2760Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2760Bank {x : Fin 6 → ℝ} (hx : x ∈ L2760Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2760TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2761 -/

def L2761Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2761Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2761Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2761Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2761Cert : NLICert6 := mkRad2Cert L2761Lo L2761Hi L2761Cq L2761Wq

def L2761W : Fin 6 → PInt := rad2W L2761Cert

theorem L2761W_le : ∀ i, (L2761Cert.wq i).toQ ≤ (L2761W i).toQ := rad2W_le _

theorem L2761W_nonneg : ∀ i, 0 ≤ (L2761Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2761Wq i).toQ := by fin_cases i <;> norm_num [L2761Wq, QR.toQ]
  exact h

theorem L2761Shape : L2761Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2761Hlo : ∀ i, ((L2761Lo i).toQ : ℝ) ≤ ((L2761Cq i).toQ : ℝ) := by
  intro i
  have h : (L2761Lo i).toQ ≤ (L2761Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2761Hhi : ∀ i, ((L2761Cq i).toQ : ℝ) ≤ ((L2761Hi i).toQ : ℝ) := by
  intro i
  have h : (L2761Cq i).toQ ≤ (L2761Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2761Hwlo : ∀ i, ((L2761Cq i).toQ : ℝ) - ((L2761Lo i).toQ : ℝ) ≤ ((L2761Wq i).toQ : ℝ) := by
  intro i
  have h : (L2761Cq i).toQ - (L2761Lo i).toQ ≤ (L2761Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2761Hwhi : ∀ i, ((L2761Hi i).toQ : ℝ) - ((L2761Cq i).toQ : ℝ) ≤ ((L2761Wq i).toQ : ℝ) := by
  intro i
  have h : (L2761Hi i).toQ - (L2761Cq i).toQ ≤ (L2761Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2761Ctx : NLCtx L2761Cert :=
  mkCtx L2761Cert L2761Hlo L2761Hhi L2761Hwlo L2761Hwhi

/-- **The packed terminal accepts `L2761`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2761Term : pCheckTerm L2761W L2761Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2761TermPos : ∀ x ∈ L2761Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2761Ctx) L2761W_le L2761W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2761Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2761Shape pshapes_len)
    L2761Shape hpos hfoldPS L2761Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2761Bank {x : Fin 6 → ℝ} (hx : x ∈ L2761Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2761TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2762 -/

def L2762Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2762Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2762Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2762Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2762Cert : NLICert6 := mkRad2Cert L2762Lo L2762Hi L2762Cq L2762Wq

def L2762W : Fin 6 → PInt := rad2W L2762Cert

theorem L2762W_le : ∀ i, (L2762Cert.wq i).toQ ≤ (L2762W i).toQ := rad2W_le _

theorem L2762W_nonneg : ∀ i, 0 ≤ (L2762Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2762Wq i).toQ := by fin_cases i <;> norm_num [L2762Wq, QR.toQ]
  exact h

theorem L2762Shape : L2762Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2762Hlo : ∀ i, ((L2762Lo i).toQ : ℝ) ≤ ((L2762Cq i).toQ : ℝ) := by
  intro i
  have h : (L2762Lo i).toQ ≤ (L2762Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2762Hhi : ∀ i, ((L2762Cq i).toQ : ℝ) ≤ ((L2762Hi i).toQ : ℝ) := by
  intro i
  have h : (L2762Cq i).toQ ≤ (L2762Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2762Hwlo : ∀ i, ((L2762Cq i).toQ : ℝ) - ((L2762Lo i).toQ : ℝ) ≤ ((L2762Wq i).toQ : ℝ) := by
  intro i
  have h : (L2762Cq i).toQ - (L2762Lo i).toQ ≤ (L2762Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2762Hwhi : ∀ i, ((L2762Hi i).toQ : ℝ) - ((L2762Cq i).toQ : ℝ) ≤ ((L2762Wq i).toQ : ℝ) := by
  intro i
  have h : (L2762Hi i).toQ - (L2762Cq i).toQ ≤ (L2762Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2762Ctx : NLCtx L2762Cert :=
  mkCtx L2762Cert L2762Hlo L2762Hhi L2762Hwlo L2762Hwhi

/-- **The packed terminal accepts `L2762`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2762Term : pCheckTerm L2762W L2762Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2762TermPos : ∀ x ∈ L2762Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2762Ctx) L2762W_le L2762W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2762Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2762Shape pshapes_len)
    L2762Shape hpos hfoldPS L2762Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2762Bank {x : Fin 6 → ℝ} (hx : x ∈ L2762Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2762TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2763 -/

def L2763Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2763Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2763Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2763Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2763Cert : NLICert6 := mkRad2Cert L2763Lo L2763Hi L2763Cq L2763Wq

def L2763W : Fin 6 → PInt := rad2W L2763Cert

theorem L2763W_le : ∀ i, (L2763Cert.wq i).toQ ≤ (L2763W i).toQ := rad2W_le _

theorem L2763W_nonneg : ∀ i, 0 ≤ (L2763Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2763Wq i).toQ := by fin_cases i <;> norm_num [L2763Wq, QR.toQ]
  exact h

theorem L2763Shape : L2763Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2763Hlo : ∀ i, ((L2763Lo i).toQ : ℝ) ≤ ((L2763Cq i).toQ : ℝ) := by
  intro i
  have h : (L2763Lo i).toQ ≤ (L2763Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2763Hhi : ∀ i, ((L2763Cq i).toQ : ℝ) ≤ ((L2763Hi i).toQ : ℝ) := by
  intro i
  have h : (L2763Cq i).toQ ≤ (L2763Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2763Hwlo : ∀ i, ((L2763Cq i).toQ : ℝ) - ((L2763Lo i).toQ : ℝ) ≤ ((L2763Wq i).toQ : ℝ) := by
  intro i
  have h : (L2763Cq i).toQ - (L2763Lo i).toQ ≤ (L2763Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2763Hwhi : ∀ i, ((L2763Hi i).toQ : ℝ) - ((L2763Cq i).toQ : ℝ) ≤ ((L2763Wq i).toQ : ℝ) := by
  intro i
  have h : (L2763Hi i).toQ - (L2763Cq i).toQ ≤ (L2763Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2763Ctx : NLCtx L2763Cert :=
  mkCtx L2763Cert L2763Hlo L2763Hhi L2763Hwlo L2763Hwhi

/-- **The packed terminal accepts `L2763`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2763Term : pCheckTerm L2763W L2763Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2763TermPos : ∀ x ∈ L2763Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2763Ctx) L2763W_le L2763W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2763Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2763Shape pshapes_len)
    L2763Shape hpos hfoldPS L2763Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2763Bank {x : Fin 6 → ℝ} (hx : x ∈ L2763Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2763TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2764 -/

def L2764Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2764Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2764Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2764Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2764Cert : NLICert6 := mkRad2Cert L2764Lo L2764Hi L2764Cq L2764Wq

def L2764W : Fin 6 → PInt := rad2W L2764Cert

theorem L2764W_le : ∀ i, (L2764Cert.wq i).toQ ≤ (L2764W i).toQ := rad2W_le _

theorem L2764W_nonneg : ∀ i, 0 ≤ (L2764Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2764Wq i).toQ := by fin_cases i <;> norm_num [L2764Wq, QR.toQ]
  exact h

theorem L2764Shape : L2764Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2764Hlo : ∀ i, ((L2764Lo i).toQ : ℝ) ≤ ((L2764Cq i).toQ : ℝ) := by
  intro i
  have h : (L2764Lo i).toQ ≤ (L2764Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2764Hhi : ∀ i, ((L2764Cq i).toQ : ℝ) ≤ ((L2764Hi i).toQ : ℝ) := by
  intro i
  have h : (L2764Cq i).toQ ≤ (L2764Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2764Hwlo : ∀ i, ((L2764Cq i).toQ : ℝ) - ((L2764Lo i).toQ : ℝ) ≤ ((L2764Wq i).toQ : ℝ) := by
  intro i
  have h : (L2764Cq i).toQ - (L2764Lo i).toQ ≤ (L2764Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2764Hwhi : ∀ i, ((L2764Hi i).toQ : ℝ) - ((L2764Cq i).toQ : ℝ) ≤ ((L2764Wq i).toQ : ℝ) := by
  intro i
  have h : (L2764Hi i).toQ - (L2764Cq i).toQ ≤ (L2764Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2764Ctx : NLCtx L2764Cert :=
  mkCtx L2764Cert L2764Hlo L2764Hhi L2764Hwlo L2764Hwhi

/-- **The packed terminal accepts `L2764`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2764Term : pCheckTerm L2764W L2764Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2764TermPos : ∀ x ∈ L2764Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2764Ctx) L2764W_le L2764W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2764Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2764Shape pshapes_len)
    L2764Shape hpos hfoldPS L2764Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2764Bank {x : Fin 6 → ℝ} (hx : x ∈ L2764Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2764TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2765 -/

def L2765Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2765Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2765Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2765Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2765Cert : NLICert6 := mkRad2Cert L2765Lo L2765Hi L2765Cq L2765Wq

def L2765W : Fin 6 → PInt := rad2W L2765Cert

theorem L2765W_le : ∀ i, (L2765Cert.wq i).toQ ≤ (L2765W i).toQ := rad2W_le _

theorem L2765W_nonneg : ∀ i, 0 ≤ (L2765Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2765Wq i).toQ := by fin_cases i <;> norm_num [L2765Wq, QR.toQ]
  exact h

theorem L2765Shape : L2765Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2765Hlo : ∀ i, ((L2765Lo i).toQ : ℝ) ≤ ((L2765Cq i).toQ : ℝ) := by
  intro i
  have h : (L2765Lo i).toQ ≤ (L2765Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2765Hhi : ∀ i, ((L2765Cq i).toQ : ℝ) ≤ ((L2765Hi i).toQ : ℝ) := by
  intro i
  have h : (L2765Cq i).toQ ≤ (L2765Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2765Hwlo : ∀ i, ((L2765Cq i).toQ : ℝ) - ((L2765Lo i).toQ : ℝ) ≤ ((L2765Wq i).toQ : ℝ) := by
  intro i
  have h : (L2765Cq i).toQ - (L2765Lo i).toQ ≤ (L2765Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2765Hwhi : ∀ i, ((L2765Hi i).toQ : ℝ) - ((L2765Cq i).toQ : ℝ) ≤ ((L2765Wq i).toQ : ℝ) := by
  intro i
  have h : (L2765Hi i).toQ - (L2765Cq i).toQ ≤ (L2765Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2765Ctx : NLCtx L2765Cert :=
  mkCtx L2765Cert L2765Hlo L2765Hhi L2765Hwlo L2765Hwhi

/-- **The packed terminal accepts `L2765`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2765Term : pCheckTerm L2765W L2765Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2765TermPos : ∀ x ∈ L2765Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2765Ctx) L2765W_le L2765W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2765Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2765Shape pshapes_len)
    L2765Shape hpos hfoldPS L2765Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2765Bank {x : Fin 6 → ℝ} (hx : x ∈ L2765Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2765TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2766 -/

def L2766Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2766Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2766Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2766Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2766Cert : NLICert6 := mkRad2Cert L2766Lo L2766Hi L2766Cq L2766Wq

def L2766W : Fin 6 → PInt := rad2W L2766Cert

theorem L2766W_le : ∀ i, (L2766Cert.wq i).toQ ≤ (L2766W i).toQ := rad2W_le _

theorem L2766W_nonneg : ∀ i, 0 ≤ (L2766Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2766Wq i).toQ := by fin_cases i <;> norm_num [L2766Wq, QR.toQ]
  exact h

theorem L2766Shape : L2766Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2766Hlo : ∀ i, ((L2766Lo i).toQ : ℝ) ≤ ((L2766Cq i).toQ : ℝ) := by
  intro i
  have h : (L2766Lo i).toQ ≤ (L2766Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2766Hhi : ∀ i, ((L2766Cq i).toQ : ℝ) ≤ ((L2766Hi i).toQ : ℝ) := by
  intro i
  have h : (L2766Cq i).toQ ≤ (L2766Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2766Hwlo : ∀ i, ((L2766Cq i).toQ : ℝ) - ((L2766Lo i).toQ : ℝ) ≤ ((L2766Wq i).toQ : ℝ) := by
  intro i
  have h : (L2766Cq i).toQ - (L2766Lo i).toQ ≤ (L2766Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2766Hwhi : ∀ i, ((L2766Hi i).toQ : ℝ) - ((L2766Cq i).toQ : ℝ) ≤ ((L2766Wq i).toQ : ℝ) := by
  intro i
  have h : (L2766Hi i).toQ - (L2766Cq i).toQ ≤ (L2766Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2766Ctx : NLCtx L2766Cert :=
  mkCtx L2766Cert L2766Hlo L2766Hhi L2766Hwlo L2766Hwhi

/-- **The packed terminal accepts `L2766`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2766Term : pCheckTerm L2766W L2766Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2766TermPos : ∀ x ∈ L2766Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2766Ctx) L2766W_le L2766W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2766Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2766Shape pshapes_len)
    L2766Shape hpos hfoldPS L2766Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2766Bank {x : Fin 6 → ℝ} (hx : x ∈ L2766Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2766TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2767 -/

def L2767Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2767Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2767Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2767Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2767Cert : NLICert6 := mkRad2Cert L2767Lo L2767Hi L2767Cq L2767Wq

def L2767W : Fin 6 → PInt := rad2W L2767Cert

theorem L2767W_le : ∀ i, (L2767Cert.wq i).toQ ≤ (L2767W i).toQ := rad2W_le _

theorem L2767W_nonneg : ∀ i, 0 ≤ (L2767Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2767Wq i).toQ := by fin_cases i <;> norm_num [L2767Wq, QR.toQ]
  exact h

theorem L2767Shape : L2767Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2767Hlo : ∀ i, ((L2767Lo i).toQ : ℝ) ≤ ((L2767Cq i).toQ : ℝ) := by
  intro i
  have h : (L2767Lo i).toQ ≤ (L2767Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2767Hhi : ∀ i, ((L2767Cq i).toQ : ℝ) ≤ ((L2767Hi i).toQ : ℝ) := by
  intro i
  have h : (L2767Cq i).toQ ≤ (L2767Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2767Hwlo : ∀ i, ((L2767Cq i).toQ : ℝ) - ((L2767Lo i).toQ : ℝ) ≤ ((L2767Wq i).toQ : ℝ) := by
  intro i
  have h : (L2767Cq i).toQ - (L2767Lo i).toQ ≤ (L2767Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2767Hwhi : ∀ i, ((L2767Hi i).toQ : ℝ) - ((L2767Cq i).toQ : ℝ) ≤ ((L2767Wq i).toQ : ℝ) := by
  intro i
  have h : (L2767Hi i).toQ - (L2767Cq i).toQ ≤ (L2767Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2767Ctx : NLCtx L2767Cert :=
  mkCtx L2767Cert L2767Hlo L2767Hhi L2767Hwlo L2767Hwhi

/-- **The packed terminal accepts `L2767`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2767Term : pCheckTerm L2767W L2767Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2767TermPos : ∀ x ∈ L2767Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2767Ctx) L2767W_le L2767W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2767Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2767Shape pshapes_len)
    L2767Shape hpos hfoldPS L2767Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2767Bank {x : Fin 6 → ℝ} (hx : x ∈ L2767Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2767TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
