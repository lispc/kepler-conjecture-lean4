/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_234 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3744 -/

def L3744Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3744Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3744Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L3744Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L3744Cert : NLICert6 := mkRad2Cert L3744Lo L3744Hi L3744Cq L3744Wq

def L3744W : Fin 6 → PInt := rad2W L3744Cert

theorem L3744W_le : ∀ i, (L3744Cert.wq i).toQ ≤ (L3744W i).toQ := rad2W_le _

theorem L3744W_nonneg : ∀ i, 0 ≤ (L3744Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3744Wq i).toQ := by fin_cases i <;> norm_num [L3744Wq, QR.toQ]
  exact h

theorem L3744Shape : L3744Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3744Hlo : ∀ i, ((L3744Lo i).toQ : ℝ) ≤ ((L3744Cq i).toQ : ℝ) := by
  intro i
  have h : (L3744Lo i).toQ ≤ (L3744Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3744Hhi : ∀ i, ((L3744Cq i).toQ : ℝ) ≤ ((L3744Hi i).toQ : ℝ) := by
  intro i
  have h : (L3744Cq i).toQ ≤ (L3744Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3744Hwlo : ∀ i, ((L3744Cq i).toQ : ℝ) - ((L3744Lo i).toQ : ℝ) ≤ ((L3744Wq i).toQ : ℝ) := by
  intro i
  have h : (L3744Cq i).toQ - (L3744Lo i).toQ ≤ (L3744Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3744Hwhi : ∀ i, ((L3744Hi i).toQ : ℝ) - ((L3744Cq i).toQ : ℝ) ≤ ((L3744Wq i).toQ : ℝ) := by
  intro i
  have h : (L3744Hi i).toQ - (L3744Cq i).toQ ≤ (L3744Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3744Ctx : NLCtx L3744Cert :=
  mkCtx L3744Cert L3744Hlo L3744Hhi L3744Hwlo L3744Hwhi

/-- **The packed terminal accepts `L3744`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3744Term : pCheckTerm L3744W L3744Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3744TermPos : ∀ x ∈ L3744Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3744Ctx) L3744W_le L3744W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3744Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3744Shape pshapes_len)
    L3744Shape hpos hfoldPS L3744Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3744Bank {x : Fin 6 → ℝ} (hx : x ∈ L3744Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3744TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3745 -/

def L3745Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L3745Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(52897 : Int), 24999⟩]
def L3745Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(420279 : Int), 199999⟩]
def L3745Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L3745Cert : NLICert6 := mkRad2Cert L3745Lo L3745Hi L3745Cq L3745Wq

def L3745W : Fin 6 → PInt := rad2W L3745Cert

theorem L3745W_le : ∀ i, (L3745Cert.wq i).toQ ≤ (L3745W i).toQ := rad2W_le _

theorem L3745W_nonneg : ∀ i, 0 ≤ (L3745Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3745Wq i).toQ := by fin_cases i <;> norm_num [L3745Wq, QR.toQ]
  exact h

theorem L3745Shape : L3745Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3745Hlo : ∀ i, ((L3745Lo i).toQ : ℝ) ≤ ((L3745Cq i).toQ : ℝ) := by
  intro i
  have h : (L3745Lo i).toQ ≤ (L3745Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3745Hhi : ∀ i, ((L3745Cq i).toQ : ℝ) ≤ ((L3745Hi i).toQ : ℝ) := by
  intro i
  have h : (L3745Cq i).toQ ≤ (L3745Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3745Hwlo : ∀ i, ((L3745Cq i).toQ : ℝ) - ((L3745Lo i).toQ : ℝ) ≤ ((L3745Wq i).toQ : ℝ) := by
  intro i
  have h : (L3745Cq i).toQ - (L3745Lo i).toQ ≤ (L3745Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3745Hwhi : ∀ i, ((L3745Hi i).toQ : ℝ) - ((L3745Cq i).toQ : ℝ) ≤ ((L3745Wq i).toQ : ℝ) := by
  intro i
  have h : (L3745Hi i).toQ - (L3745Cq i).toQ ≤ (L3745Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3745Ctx : NLCtx L3745Cert :=
  mkCtx L3745Cert L3745Hlo L3745Hhi L3745Hwlo L3745Hwhi

/-- **The packed terminal accepts `L3745`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3745Term : pCheckTerm L3745W L3745Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3745TermPos : ∀ x ∈ L3745Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3745Ctx) L3745W_le L3745W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3745Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3745Shape pshapes_len)
    L3745Shape hpos hfoldPS L3745Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3745Bank {x : Fin 6 → ℝ} (hx : x ∈ L3745Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3745TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3746 -/

def L3746Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L3746Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(52897 : Int), 24999⟩]
def L3746Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(420279 : Int), 199999⟩]
def L3746Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L3746Cert : NLICert6 := mkRad2Cert L3746Lo L3746Hi L3746Cq L3746Wq

def L3746W : Fin 6 → PInt := rad2W L3746Cert

theorem L3746W_le : ∀ i, (L3746Cert.wq i).toQ ≤ (L3746W i).toQ := rad2W_le _

theorem L3746W_nonneg : ∀ i, 0 ≤ (L3746Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3746Wq i).toQ := by fin_cases i <;> norm_num [L3746Wq, QR.toQ]
  exact h

theorem L3746Shape : L3746Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3746Hlo : ∀ i, ((L3746Lo i).toQ : ℝ) ≤ ((L3746Cq i).toQ : ℝ) := by
  intro i
  have h : (L3746Lo i).toQ ≤ (L3746Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3746Hhi : ∀ i, ((L3746Cq i).toQ : ℝ) ≤ ((L3746Hi i).toQ : ℝ) := by
  intro i
  have h : (L3746Cq i).toQ ≤ (L3746Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3746Hwlo : ∀ i, ((L3746Cq i).toQ : ℝ) - ((L3746Lo i).toQ : ℝ) ≤ ((L3746Wq i).toQ : ℝ) := by
  intro i
  have h : (L3746Cq i).toQ - (L3746Lo i).toQ ≤ (L3746Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3746Hwhi : ∀ i, ((L3746Hi i).toQ : ℝ) - ((L3746Cq i).toQ : ℝ) ≤ ((L3746Wq i).toQ : ℝ) := by
  intro i
  have h : (L3746Hi i).toQ - (L3746Cq i).toQ ≤ (L3746Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3746Ctx : NLCtx L3746Cert :=
  mkCtx L3746Cert L3746Hlo L3746Hhi L3746Hwlo L3746Hwhi

/-- **The packed terminal accepts `L3746`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3746Term : pCheckTerm L3746W L3746Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3746TermPos : ∀ x ∈ L3746Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3746Ctx) L3746W_le L3746W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3746Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3746Shape pshapes_len)
    L3746Shape hpos hfoldPS L3746Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3746Bank {x : Fin 6 → ℝ} (hx : x ∈ L3746Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3746TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3747 -/

def L3747Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L3747Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3747Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L3747Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L3747Cert : NLICert6 := mkRad2Cert L3747Lo L3747Hi L3747Cq L3747Wq

def L3747W : Fin 6 → PInt := rad2W L3747Cert

theorem L3747W_le : ∀ i, (L3747Cert.wq i).toQ ≤ (L3747W i).toQ := rad2W_le _

theorem L3747W_nonneg : ∀ i, 0 ≤ (L3747Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3747Wq i).toQ := by fin_cases i <;> norm_num [L3747Wq, QR.toQ]
  exact h

theorem L3747Shape : L3747Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3747Hlo : ∀ i, ((L3747Lo i).toQ : ℝ) ≤ ((L3747Cq i).toQ : ℝ) := by
  intro i
  have h : (L3747Lo i).toQ ≤ (L3747Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3747Hhi : ∀ i, ((L3747Cq i).toQ : ℝ) ≤ ((L3747Hi i).toQ : ℝ) := by
  intro i
  have h : (L3747Cq i).toQ ≤ (L3747Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3747Hwlo : ∀ i, ((L3747Cq i).toQ : ℝ) - ((L3747Lo i).toQ : ℝ) ≤ ((L3747Wq i).toQ : ℝ) := by
  intro i
  have h : (L3747Cq i).toQ - (L3747Lo i).toQ ≤ (L3747Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3747Hwhi : ∀ i, ((L3747Hi i).toQ : ℝ) - ((L3747Cq i).toQ : ℝ) ≤ ((L3747Wq i).toQ : ℝ) := by
  intro i
  have h : (L3747Hi i).toQ - (L3747Cq i).toQ ≤ (L3747Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3747Ctx : NLCtx L3747Cert :=
  mkCtx L3747Cert L3747Hlo L3747Hhi L3747Hwlo L3747Hwhi

/-- **The packed terminal accepts `L3747`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3747Term : pCheckTerm L3747W L3747Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3747TermPos : ∀ x ∈ L3747Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3747Ctx) L3747W_le L3747W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3747Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3747Shape pshapes_len)
    L3747Shape hpos hfoldPS L3747Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3747Bank {x : Fin 6 → ℝ} (hx : x ∈ L3747Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3747TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3748 -/

def L3748Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L3748Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3748Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L3748Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L3748Cert : NLICert6 := mkRad2Cert L3748Lo L3748Hi L3748Cq L3748Wq

def L3748W : Fin 6 → PInt := rad2W L3748Cert

theorem L3748W_le : ∀ i, (L3748Cert.wq i).toQ ≤ (L3748W i).toQ := rad2W_le _

theorem L3748W_nonneg : ∀ i, 0 ≤ (L3748Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3748Wq i).toQ := by fin_cases i <;> norm_num [L3748Wq, QR.toQ]
  exact h

theorem L3748Shape : L3748Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3748Hlo : ∀ i, ((L3748Lo i).toQ : ℝ) ≤ ((L3748Cq i).toQ : ℝ) := by
  intro i
  have h : (L3748Lo i).toQ ≤ (L3748Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3748Hhi : ∀ i, ((L3748Cq i).toQ : ℝ) ≤ ((L3748Hi i).toQ : ℝ) := by
  intro i
  have h : (L3748Cq i).toQ ≤ (L3748Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3748Hwlo : ∀ i, ((L3748Cq i).toQ : ℝ) - ((L3748Lo i).toQ : ℝ) ≤ ((L3748Wq i).toQ : ℝ) := by
  intro i
  have h : (L3748Cq i).toQ - (L3748Lo i).toQ ≤ (L3748Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3748Hwhi : ∀ i, ((L3748Hi i).toQ : ℝ) - ((L3748Cq i).toQ : ℝ) ≤ ((L3748Wq i).toQ : ℝ) := by
  intro i
  have h : (L3748Hi i).toQ - (L3748Cq i).toQ ≤ (L3748Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3748Ctx : NLCtx L3748Cert :=
  mkCtx L3748Cert L3748Hlo L3748Hhi L3748Hwlo L3748Hwhi

/-- **The packed terminal accepts `L3748`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3748Term : pCheckTerm L3748W L3748Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3748TermPos : ∀ x ∈ L3748Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3748Ctx) L3748W_le L3748W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3748Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3748Shape pshapes_len)
    L3748Shape hpos hfoldPS L3748Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3748Bank {x : Fin 6 → ℝ} (hx : x ∈ L3748Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3748TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3749 -/

def L3749Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3749Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3749Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L3749Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3749Cert : NLICert6 := mkRad2Cert L3749Lo L3749Hi L3749Cq L3749Wq

def L3749W : Fin 6 → PInt := rad2W L3749Cert

theorem L3749W_le : ∀ i, (L3749Cert.wq i).toQ ≤ (L3749W i).toQ := rad2W_le _

theorem L3749W_nonneg : ∀ i, 0 ≤ (L3749Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3749Wq i).toQ := by fin_cases i <;> norm_num [L3749Wq, QR.toQ]
  exact h

theorem L3749Shape : L3749Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3749Hlo : ∀ i, ((L3749Lo i).toQ : ℝ) ≤ ((L3749Cq i).toQ : ℝ) := by
  intro i
  have h : (L3749Lo i).toQ ≤ (L3749Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3749Hhi : ∀ i, ((L3749Cq i).toQ : ℝ) ≤ ((L3749Hi i).toQ : ℝ) := by
  intro i
  have h : (L3749Cq i).toQ ≤ (L3749Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3749Hwlo : ∀ i, ((L3749Cq i).toQ : ℝ) - ((L3749Lo i).toQ : ℝ) ≤ ((L3749Wq i).toQ : ℝ) := by
  intro i
  have h : (L3749Cq i).toQ - (L3749Lo i).toQ ≤ (L3749Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3749Hwhi : ∀ i, ((L3749Hi i).toQ : ℝ) - ((L3749Cq i).toQ : ℝ) ≤ ((L3749Wq i).toQ : ℝ) := by
  intro i
  have h : (L3749Hi i).toQ - (L3749Cq i).toQ ≤ (L3749Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3749Ctx : NLCtx L3749Cert :=
  mkCtx L3749Cert L3749Hlo L3749Hhi L3749Hwlo L3749Hwhi

/-- **The packed terminal accepts `L3749`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3749Term : pCheckTerm L3749W L3749Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3749TermPos : ∀ x ∈ L3749Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3749Ctx) L3749W_le L3749W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3749Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3749Shape pshapes_len)
    L3749Shape hpos hfoldPS L3749Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3749Bank {x : Fin 6 → ℝ} (hx : x ∈ L3749Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3749TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3750 -/

def L3750Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3750Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3750Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L3750Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3750Cert : NLICert6 := mkRad2Cert L3750Lo L3750Hi L3750Cq L3750Wq

def L3750W : Fin 6 → PInt := rad2W L3750Cert

theorem L3750W_le : ∀ i, (L3750Cert.wq i).toQ ≤ (L3750W i).toQ := rad2W_le _

theorem L3750W_nonneg : ∀ i, 0 ≤ (L3750Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3750Wq i).toQ := by fin_cases i <;> norm_num [L3750Wq, QR.toQ]
  exact h

theorem L3750Shape : L3750Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3750Hlo : ∀ i, ((L3750Lo i).toQ : ℝ) ≤ ((L3750Cq i).toQ : ℝ) := by
  intro i
  have h : (L3750Lo i).toQ ≤ (L3750Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3750Hhi : ∀ i, ((L3750Cq i).toQ : ℝ) ≤ ((L3750Hi i).toQ : ℝ) := by
  intro i
  have h : (L3750Cq i).toQ ≤ (L3750Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3750Hwlo : ∀ i, ((L3750Cq i).toQ : ℝ) - ((L3750Lo i).toQ : ℝ) ≤ ((L3750Wq i).toQ : ℝ) := by
  intro i
  have h : (L3750Cq i).toQ - (L3750Lo i).toQ ≤ (L3750Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3750Hwhi : ∀ i, ((L3750Hi i).toQ : ℝ) - ((L3750Cq i).toQ : ℝ) ≤ ((L3750Wq i).toQ : ℝ) := by
  intro i
  have h : (L3750Hi i).toQ - (L3750Cq i).toQ ≤ (L3750Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3750Ctx : NLCtx L3750Cert :=
  mkCtx L3750Cert L3750Hlo L3750Hhi L3750Hwlo L3750Hwhi

/-- **The packed terminal accepts `L3750`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3750Term : pCheckTerm L3750W L3750Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3750TermPos : ∀ x ∈ L3750Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3750Ctx) L3750W_le L3750W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3750Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3750Shape pshapes_len)
    L3750Shape hpos hfoldPS L3750Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3750Bank {x : Fin 6 → ℝ} (hx : x ∈ L3750Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3750TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3751 -/

def L3751Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L3751Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3751Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(426073 : Int), 199999⟩]
def L3751Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L3751Cert : NLICert6 := mkRad2Cert L3751Lo L3751Hi L3751Cq L3751Wq

def L3751W : Fin 6 → PInt := rad2W L3751Cert

theorem L3751W_le : ∀ i, (L3751Cert.wq i).toQ ≤ (L3751W i).toQ := rad2W_le _

theorem L3751W_nonneg : ∀ i, 0 ≤ (L3751Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3751Wq i).toQ := by fin_cases i <;> norm_num [L3751Wq, QR.toQ]
  exact h

theorem L3751Shape : L3751Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3751Hlo : ∀ i, ((L3751Lo i).toQ : ℝ) ≤ ((L3751Cq i).toQ : ℝ) := by
  intro i
  have h : (L3751Lo i).toQ ≤ (L3751Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3751Hhi : ∀ i, ((L3751Cq i).toQ : ℝ) ≤ ((L3751Hi i).toQ : ℝ) := by
  intro i
  have h : (L3751Cq i).toQ ≤ (L3751Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3751Hwlo : ∀ i, ((L3751Cq i).toQ : ℝ) - ((L3751Lo i).toQ : ℝ) ≤ ((L3751Wq i).toQ : ℝ) := by
  intro i
  have h : (L3751Cq i).toQ - (L3751Lo i).toQ ≤ (L3751Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3751Hwhi : ∀ i, ((L3751Hi i).toQ : ℝ) - ((L3751Cq i).toQ : ℝ) ≤ ((L3751Wq i).toQ : ℝ) := by
  intro i
  have h : (L3751Hi i).toQ - (L3751Cq i).toQ ≤ (L3751Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3751Ctx : NLCtx L3751Cert :=
  mkCtx L3751Cert L3751Hlo L3751Hhi L3751Hwlo L3751Hwhi

/-- **The packed terminal accepts `L3751`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3751Term : pCheckTerm L3751W L3751Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3751TermPos : ∀ x ∈ L3751Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3751Ctx) L3751W_le L3751W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3751Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3751Shape pshapes_len)
    L3751Shape hpos hfoldPS L3751Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3751Bank {x : Fin 6 → ℝ} (hx : x ∈ L3751Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3751TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3752 -/

def L3752Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(52897 : Int), 24999⟩]
def L3752Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3752Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(426073 : Int), 199999⟩]
def L3752Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L3752Cert : NLICert6 := mkRad2Cert L3752Lo L3752Hi L3752Cq L3752Wq

def L3752W : Fin 6 → PInt := rad2W L3752Cert

theorem L3752W_le : ∀ i, (L3752Cert.wq i).toQ ≤ (L3752W i).toQ := rad2W_le _

theorem L3752W_nonneg : ∀ i, 0 ≤ (L3752Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3752Wq i).toQ := by fin_cases i <;> norm_num [L3752Wq, QR.toQ]
  exact h

theorem L3752Shape : L3752Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3752Hlo : ∀ i, ((L3752Lo i).toQ : ℝ) ≤ ((L3752Cq i).toQ : ℝ) := by
  intro i
  have h : (L3752Lo i).toQ ≤ (L3752Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3752Hhi : ∀ i, ((L3752Cq i).toQ : ℝ) ≤ ((L3752Hi i).toQ : ℝ) := by
  intro i
  have h : (L3752Cq i).toQ ≤ (L3752Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3752Hwlo : ∀ i, ((L3752Cq i).toQ : ℝ) - ((L3752Lo i).toQ : ℝ) ≤ ((L3752Wq i).toQ : ℝ) := by
  intro i
  have h : (L3752Cq i).toQ - (L3752Lo i).toQ ≤ (L3752Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3752Hwhi : ∀ i, ((L3752Hi i).toQ : ℝ) - ((L3752Cq i).toQ : ℝ) ≤ ((L3752Wq i).toQ : ℝ) := by
  intro i
  have h : (L3752Hi i).toQ - (L3752Cq i).toQ ≤ (L3752Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3752Ctx : NLCtx L3752Cert :=
  mkCtx L3752Cert L3752Hlo L3752Hhi L3752Hwlo L3752Hwhi

/-- **The packed terminal accepts `L3752`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3752Term : pCheckTerm L3752W L3752Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3752TermPos : ∀ x ∈ L3752Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3752Ctx) L3752W_le L3752W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3752Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3752Shape pshapes_len)
    L3752Shape hpos hfoldPS L3752Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3752Bank {x : Fin 6 → ℝ} (hx : x ∈ L3752Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3752TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3753 -/

def L3753Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3753Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L3753Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L3753Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3753Cert : NLICert6 := mkRad2Cert L3753Lo L3753Hi L3753Cq L3753Wq

def L3753W : Fin 6 → PInt := rad2W L3753Cert

theorem L3753W_le : ∀ i, (L3753Cert.wq i).toQ ≤ (L3753W i).toQ := rad2W_le _

theorem L3753W_nonneg : ∀ i, 0 ≤ (L3753Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3753Wq i).toQ := by fin_cases i <;> norm_num [L3753Wq, QR.toQ]
  exact h

theorem L3753Shape : L3753Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3753Hlo : ∀ i, ((L3753Lo i).toQ : ℝ) ≤ ((L3753Cq i).toQ : ℝ) := by
  intro i
  have h : (L3753Lo i).toQ ≤ (L3753Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3753Hhi : ∀ i, ((L3753Cq i).toQ : ℝ) ≤ ((L3753Hi i).toQ : ℝ) := by
  intro i
  have h : (L3753Cq i).toQ ≤ (L3753Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3753Hwlo : ∀ i, ((L3753Cq i).toQ : ℝ) - ((L3753Lo i).toQ : ℝ) ≤ ((L3753Wq i).toQ : ℝ) := by
  intro i
  have h : (L3753Cq i).toQ - (L3753Lo i).toQ ≤ (L3753Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3753Hwhi : ∀ i, ((L3753Hi i).toQ : ℝ) - ((L3753Cq i).toQ : ℝ) ≤ ((L3753Wq i).toQ : ℝ) := by
  intro i
  have h : (L3753Hi i).toQ - (L3753Cq i).toQ ≤ (L3753Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3753Ctx : NLCtx L3753Cert :=
  mkCtx L3753Cert L3753Hlo L3753Hhi L3753Hwlo L3753Hwhi

/-- **The packed terminal accepts `L3753`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3753Term : pCheckTerm L3753W L3753Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3753TermPos : ∀ x ∈ L3753Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3753Ctx) L3753W_le L3753W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3753Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3753Shape pshapes_len)
    L3753Shape hpos hfoldPS L3753Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3753Bank {x : Fin 6 → ℝ} (hx : x ∈ L3753Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3753TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3754 -/

def L3754Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3754Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L3754Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L3754Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3754Cert : NLICert6 := mkRad2Cert L3754Lo L3754Hi L3754Cq L3754Wq

def L3754W : Fin 6 → PInt := rad2W L3754Cert

theorem L3754W_le : ∀ i, (L3754Cert.wq i).toQ ≤ (L3754W i).toQ := rad2W_le _

theorem L3754W_nonneg : ∀ i, 0 ≤ (L3754Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3754Wq i).toQ := by fin_cases i <;> norm_num [L3754Wq, QR.toQ]
  exact h

theorem L3754Shape : L3754Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3754Hlo : ∀ i, ((L3754Lo i).toQ : ℝ) ≤ ((L3754Cq i).toQ : ℝ) := by
  intro i
  have h : (L3754Lo i).toQ ≤ (L3754Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3754Hhi : ∀ i, ((L3754Cq i).toQ : ℝ) ≤ ((L3754Hi i).toQ : ℝ) := by
  intro i
  have h : (L3754Cq i).toQ ≤ (L3754Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3754Hwlo : ∀ i, ((L3754Cq i).toQ : ℝ) - ((L3754Lo i).toQ : ℝ) ≤ ((L3754Wq i).toQ : ℝ) := by
  intro i
  have h : (L3754Cq i).toQ - (L3754Lo i).toQ ≤ (L3754Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3754Hwhi : ∀ i, ((L3754Hi i).toQ : ℝ) - ((L3754Cq i).toQ : ℝ) ≤ ((L3754Wq i).toQ : ℝ) := by
  intro i
  have h : (L3754Hi i).toQ - (L3754Cq i).toQ ≤ (L3754Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3754Ctx : NLCtx L3754Cert :=
  mkCtx L3754Cert L3754Hlo L3754Hhi L3754Hwlo L3754Hwhi

/-- **The packed terminal accepts `L3754`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3754Term : pCheckTerm L3754W L3754Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3754TermPos : ∀ x ∈ L3754Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3754Ctx) L3754W_le L3754W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3754Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3754Shape pshapes_len)
    L3754Shape hpos hfoldPS L3754Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3754Bank {x : Fin 6 → ℝ} (hx : x ∈ L3754Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3754TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3755 -/

def L3755Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L3755Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L3755Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L3755Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3755Cert : NLICert6 := mkRad2Cert L3755Lo L3755Hi L3755Cq L3755Wq

def L3755W : Fin 6 → PInt := rad2W L3755Cert

theorem L3755W_le : ∀ i, (L3755Cert.wq i).toQ ≤ (L3755W i).toQ := rad2W_le _

theorem L3755W_nonneg : ∀ i, 0 ≤ (L3755Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3755Wq i).toQ := by fin_cases i <;> norm_num [L3755Wq, QR.toQ]
  exact h

theorem L3755Shape : L3755Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3755Hlo : ∀ i, ((L3755Lo i).toQ : ℝ) ≤ ((L3755Cq i).toQ : ℝ) := by
  intro i
  have h : (L3755Lo i).toQ ≤ (L3755Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3755Hhi : ∀ i, ((L3755Cq i).toQ : ℝ) ≤ ((L3755Hi i).toQ : ℝ) := by
  intro i
  have h : (L3755Cq i).toQ ≤ (L3755Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3755Hwlo : ∀ i, ((L3755Cq i).toQ : ℝ) - ((L3755Lo i).toQ : ℝ) ≤ ((L3755Wq i).toQ : ℝ) := by
  intro i
  have h : (L3755Cq i).toQ - (L3755Lo i).toQ ≤ (L3755Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3755Hwhi : ∀ i, ((L3755Hi i).toQ : ℝ) - ((L3755Cq i).toQ : ℝ) ≤ ((L3755Wq i).toQ : ℝ) := by
  intro i
  have h : (L3755Hi i).toQ - (L3755Cq i).toQ ≤ (L3755Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3755Ctx : NLCtx L3755Cert :=
  mkCtx L3755Cert L3755Hlo L3755Hhi L3755Hwlo L3755Hwhi

/-- **The packed terminal accepts `L3755`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3755Term : pCheckTerm L3755W L3755Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3755TermPos : ∀ x ∈ L3755Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3755Ctx) L3755W_le L3755W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3755Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3755Shape pshapes_len)
    L3755Shape hpos hfoldPS L3755Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3755Bank {x : Fin 6 → ℝ} (hx : x ∈ L3755Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3755TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3756 -/

def L3756Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L3756Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L3756Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L3756Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3756Cert : NLICert6 := mkRad2Cert L3756Lo L3756Hi L3756Cq L3756Wq

def L3756W : Fin 6 → PInt := rad2W L3756Cert

theorem L3756W_le : ∀ i, (L3756Cert.wq i).toQ ≤ (L3756W i).toQ := rad2W_le _

theorem L3756W_nonneg : ∀ i, 0 ≤ (L3756Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3756Wq i).toQ := by fin_cases i <;> norm_num [L3756Wq, QR.toQ]
  exact h

theorem L3756Shape : L3756Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3756Hlo : ∀ i, ((L3756Lo i).toQ : ℝ) ≤ ((L3756Cq i).toQ : ℝ) := by
  intro i
  have h : (L3756Lo i).toQ ≤ (L3756Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3756Hhi : ∀ i, ((L3756Cq i).toQ : ℝ) ≤ ((L3756Hi i).toQ : ℝ) := by
  intro i
  have h : (L3756Cq i).toQ ≤ (L3756Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3756Hwlo : ∀ i, ((L3756Cq i).toQ : ℝ) - ((L3756Lo i).toQ : ℝ) ≤ ((L3756Wq i).toQ : ℝ) := by
  intro i
  have h : (L3756Cq i).toQ - (L3756Lo i).toQ ≤ (L3756Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3756Hwhi : ∀ i, ((L3756Hi i).toQ : ℝ) - ((L3756Cq i).toQ : ℝ) ≤ ((L3756Wq i).toQ : ℝ) := by
  intro i
  have h : (L3756Hi i).toQ - (L3756Cq i).toQ ≤ (L3756Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3756Ctx : NLCtx L3756Cert :=
  mkCtx L3756Cert L3756Hlo L3756Hhi L3756Hwlo L3756Hwhi

/-- **The packed terminal accepts `L3756`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3756Term : pCheckTerm L3756W L3756Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3756TermPos : ∀ x ∈ L3756Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3756Ctx) L3756W_le L3756W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3756Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3756Shape pshapes_len)
    L3756Shape hpos hfoldPS L3756Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3756Bank {x : Fin 6 → ℝ} (hx : x ∈ L3756Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3756TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
