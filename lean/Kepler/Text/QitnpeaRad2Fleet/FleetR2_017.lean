/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_017 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0272 -/

def L0272Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0272Hi : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0272Cq : Fin 6 → QR := ![⟨(411017 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0272Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0272Cert : NLICert6 := mkRad2Cert L0272Lo L0272Hi L0272Cq L0272Wq

def L0272W : Fin 6 → PInt := rad2W L0272Cert

theorem L0272W_le : ∀ i, (L0272Cert.wq i).toQ ≤ (L0272W i).toQ := rad2W_le _

theorem L0272W_nonneg : ∀ i, 0 ≤ (L0272Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0272Wq i).toQ := by fin_cases i <;> norm_num [L0272Wq, QR.toQ]
  exact h

theorem L0272Shape : L0272Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0272Hlo : ∀ i, ((L0272Lo i).toQ : ℝ) ≤ ((L0272Cq i).toQ : ℝ) := by
  intro i
  have h : (L0272Lo i).toQ ≤ (L0272Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0272Hhi : ∀ i, ((L0272Cq i).toQ : ℝ) ≤ ((L0272Hi i).toQ : ℝ) := by
  intro i
  have h : (L0272Cq i).toQ ≤ (L0272Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0272Hwlo : ∀ i, ((L0272Cq i).toQ : ℝ) - ((L0272Lo i).toQ : ℝ) ≤ ((L0272Wq i).toQ : ℝ) := by
  intro i
  have h : (L0272Cq i).toQ - (L0272Lo i).toQ ≤ (L0272Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0272Hwhi : ∀ i, ((L0272Hi i).toQ : ℝ) - ((L0272Cq i).toQ : ℝ) ≤ ((L0272Wq i).toQ : ℝ) := by
  intro i
  have h : (L0272Hi i).toQ - (L0272Cq i).toQ ≤ (L0272Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0272Ctx : NLCtx L0272Cert :=
  mkCtx L0272Cert L0272Hlo L0272Hhi L0272Hwlo L0272Hwhi

/-- **The packed terminal accepts `L0272`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0272Term : pCheckTerm L0272W L0272Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0272TermPos : ∀ x ∈ L0272Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0272Ctx) L0272W_le L0272W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0272Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0272Shape pshapes_len)
    L0272Shape hpos hfoldPS L0272Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0272Bank {x : Fin 6 → ℝ} (hx : x ∈ L0272Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0272TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0273 -/

def L0273Lo : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0273Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0273Cq : Fin 6 → QR := ![⟨(414763 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0273Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0273Cert : NLICert6 := mkRad2Cert L0273Lo L0273Hi L0273Cq L0273Wq

def L0273W : Fin 6 → PInt := rad2W L0273Cert

theorem L0273W_le : ∀ i, (L0273Cert.wq i).toQ ≤ (L0273W i).toQ := rad2W_le _

theorem L0273W_nonneg : ∀ i, 0 ≤ (L0273Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0273Wq i).toQ := by fin_cases i <;> norm_num [L0273Wq, QR.toQ]
  exact h

theorem L0273Shape : L0273Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0273Hlo : ∀ i, ((L0273Lo i).toQ : ℝ) ≤ ((L0273Cq i).toQ : ℝ) := by
  intro i
  have h : (L0273Lo i).toQ ≤ (L0273Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0273Hhi : ∀ i, ((L0273Cq i).toQ : ℝ) ≤ ((L0273Hi i).toQ : ℝ) := by
  intro i
  have h : (L0273Cq i).toQ ≤ (L0273Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0273Hwlo : ∀ i, ((L0273Cq i).toQ : ℝ) - ((L0273Lo i).toQ : ℝ) ≤ ((L0273Wq i).toQ : ℝ) := by
  intro i
  have h : (L0273Cq i).toQ - (L0273Lo i).toQ ≤ (L0273Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0273Hwhi : ∀ i, ((L0273Hi i).toQ : ℝ) - ((L0273Cq i).toQ : ℝ) ≤ ((L0273Wq i).toQ : ℝ) := by
  intro i
  have h : (L0273Hi i).toQ - (L0273Cq i).toQ ≤ (L0273Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0273Ctx : NLCtx L0273Cert :=
  mkCtx L0273Cert L0273Hlo L0273Hhi L0273Hwlo L0273Hwhi

/-- **The packed terminal accepts `L0273`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0273Term : pCheckTerm L0273W L0273Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0273TermPos : ∀ x ∈ L0273Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0273Ctx) L0273W_le L0273W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0273Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0273Shape pshapes_len)
    L0273Shape hpos hfoldPS L0273Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0273Bank {x : Fin 6 → ℝ} (hx : x ∈ L0273Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0273TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0274 -/

def L0274Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0274Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0274Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0274Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0274Cert : NLICert6 := mkRad2Cert L0274Lo L0274Hi L0274Cq L0274Wq

def L0274W : Fin 6 → PInt := rad2W L0274Cert

theorem L0274W_le : ∀ i, (L0274Cert.wq i).toQ ≤ (L0274W i).toQ := rad2W_le _

theorem L0274W_nonneg : ∀ i, 0 ≤ (L0274Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0274Wq i).toQ := by fin_cases i <;> norm_num [L0274Wq, QR.toQ]
  exact h

theorem L0274Shape : L0274Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0274Hlo : ∀ i, ((L0274Lo i).toQ : ℝ) ≤ ((L0274Cq i).toQ : ℝ) := by
  intro i
  have h : (L0274Lo i).toQ ≤ (L0274Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0274Hhi : ∀ i, ((L0274Cq i).toQ : ℝ) ≤ ((L0274Hi i).toQ : ℝ) := by
  intro i
  have h : (L0274Cq i).toQ ≤ (L0274Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0274Hwlo : ∀ i, ((L0274Cq i).toQ : ℝ) - ((L0274Lo i).toQ : ℝ) ≤ ((L0274Wq i).toQ : ℝ) := by
  intro i
  have h : (L0274Cq i).toQ - (L0274Lo i).toQ ≤ (L0274Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0274Hwhi : ∀ i, ((L0274Hi i).toQ : ℝ) - ((L0274Cq i).toQ : ℝ) ≤ ((L0274Wq i).toQ : ℝ) := by
  intro i
  have h : (L0274Hi i).toQ - (L0274Cq i).toQ ≤ (L0274Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0274Ctx : NLCtx L0274Cert :=
  mkCtx L0274Cert L0274Hlo L0274Hhi L0274Hwlo L0274Hwhi

/-- **The packed terminal accepts `L0274`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0274Term : pCheckTerm L0274W L0274Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0274TermPos : ∀ x ∈ L0274Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0274Ctx) L0274W_le L0274W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0274Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0274Shape pshapes_len)
    L0274Shape hpos hfoldPS L0274Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0274Bank {x : Fin 6 → ℝ} (hx : x ∈ L0274Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0274TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0275 -/

def L0275Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0275Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0275Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0275Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0275Cert : NLICert6 := mkRad2Cert L0275Lo L0275Hi L0275Cq L0275Wq

def L0275W : Fin 6 → PInt := rad2W L0275Cert

theorem L0275W_le : ∀ i, (L0275Cert.wq i).toQ ≤ (L0275W i).toQ := rad2W_le _

theorem L0275W_nonneg : ∀ i, 0 ≤ (L0275Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0275Wq i).toQ := by fin_cases i <;> norm_num [L0275Wq, QR.toQ]
  exact h

theorem L0275Shape : L0275Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0275Hlo : ∀ i, ((L0275Lo i).toQ : ℝ) ≤ ((L0275Cq i).toQ : ℝ) := by
  intro i
  have h : (L0275Lo i).toQ ≤ (L0275Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0275Hhi : ∀ i, ((L0275Cq i).toQ : ℝ) ≤ ((L0275Hi i).toQ : ℝ) := by
  intro i
  have h : (L0275Cq i).toQ ≤ (L0275Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0275Hwlo : ∀ i, ((L0275Cq i).toQ : ℝ) - ((L0275Lo i).toQ : ℝ) ≤ ((L0275Wq i).toQ : ℝ) := by
  intro i
  have h : (L0275Cq i).toQ - (L0275Lo i).toQ ≤ (L0275Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0275Hwhi : ∀ i, ((L0275Hi i).toQ : ℝ) - ((L0275Cq i).toQ : ℝ) ≤ ((L0275Wq i).toQ : ℝ) := by
  intro i
  have h : (L0275Hi i).toQ - (L0275Cq i).toQ ≤ (L0275Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0275Ctx : NLCtx L0275Cert :=
  mkCtx L0275Cert L0275Hlo L0275Hhi L0275Hwlo L0275Hwhi

/-- **The packed terminal accepts `L0275`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0275Term : pCheckTerm L0275W L0275Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0275TermPos : ∀ x ∈ L0275Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0275Ctx) L0275W_le L0275W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0275Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0275Shape pshapes_len)
    L0275Shape hpos hfoldPS L0275Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0275Bank {x : Fin 6 → ℝ} (hx : x ∈ L0275Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0275TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0276 -/

def L0276Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0276Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0276Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0276Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0276Cert : NLICert6 := mkRad2Cert L0276Lo L0276Hi L0276Cq L0276Wq

def L0276W : Fin 6 → PInt := rad2W L0276Cert

theorem L0276W_le : ∀ i, (L0276Cert.wq i).toQ ≤ (L0276W i).toQ := rad2W_le _

theorem L0276W_nonneg : ∀ i, 0 ≤ (L0276Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0276Wq i).toQ := by fin_cases i <;> norm_num [L0276Wq, QR.toQ]
  exact h

theorem L0276Shape : L0276Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0276Hlo : ∀ i, ((L0276Lo i).toQ : ℝ) ≤ ((L0276Cq i).toQ : ℝ) := by
  intro i
  have h : (L0276Lo i).toQ ≤ (L0276Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0276Hhi : ∀ i, ((L0276Cq i).toQ : ℝ) ≤ ((L0276Hi i).toQ : ℝ) := by
  intro i
  have h : (L0276Cq i).toQ ≤ (L0276Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0276Hwlo : ∀ i, ((L0276Cq i).toQ : ℝ) - ((L0276Lo i).toQ : ℝ) ≤ ((L0276Wq i).toQ : ℝ) := by
  intro i
  have h : (L0276Cq i).toQ - (L0276Lo i).toQ ≤ (L0276Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0276Hwhi : ∀ i, ((L0276Hi i).toQ : ℝ) - ((L0276Cq i).toQ : ℝ) ≤ ((L0276Wq i).toQ : ℝ) := by
  intro i
  have h : (L0276Hi i).toQ - (L0276Cq i).toQ ≤ (L0276Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0276Ctx : NLCtx L0276Cert :=
  mkCtx L0276Cert L0276Hlo L0276Hhi L0276Hwlo L0276Hwhi

/-- **The packed terminal accepts `L0276`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0276Term : pCheckTerm L0276W L0276Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0276TermPos : ∀ x ∈ L0276Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0276Ctx) L0276W_le L0276W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0276Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0276Shape pshapes_len)
    L0276Shape hpos hfoldPS L0276Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0276Bank {x : Fin 6 → ℝ} (hx : x ∈ L0276Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0276TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0277 -/

def L0277Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0277Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0277Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0277Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0277Cert : NLICert6 := mkRad2Cert L0277Lo L0277Hi L0277Cq L0277Wq

def L0277W : Fin 6 → PInt := rad2W L0277Cert

theorem L0277W_le : ∀ i, (L0277Cert.wq i).toQ ≤ (L0277W i).toQ := rad2W_le _

theorem L0277W_nonneg : ∀ i, 0 ≤ (L0277Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0277Wq i).toQ := by fin_cases i <;> norm_num [L0277Wq, QR.toQ]
  exact h

theorem L0277Shape : L0277Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0277Hlo : ∀ i, ((L0277Lo i).toQ : ℝ) ≤ ((L0277Cq i).toQ : ℝ) := by
  intro i
  have h : (L0277Lo i).toQ ≤ (L0277Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0277Hhi : ∀ i, ((L0277Cq i).toQ : ℝ) ≤ ((L0277Hi i).toQ : ℝ) := by
  intro i
  have h : (L0277Cq i).toQ ≤ (L0277Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0277Hwlo : ∀ i, ((L0277Cq i).toQ : ℝ) - ((L0277Lo i).toQ : ℝ) ≤ ((L0277Wq i).toQ : ℝ) := by
  intro i
  have h : (L0277Cq i).toQ - (L0277Lo i).toQ ≤ (L0277Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0277Hwhi : ∀ i, ((L0277Hi i).toQ : ℝ) - ((L0277Cq i).toQ : ℝ) ≤ ((L0277Wq i).toQ : ℝ) := by
  intro i
  have h : (L0277Hi i).toQ - (L0277Cq i).toQ ≤ (L0277Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0277Ctx : NLCtx L0277Cert :=
  mkCtx L0277Cert L0277Hlo L0277Hhi L0277Hwlo L0277Hwhi

/-- **The packed terminal accepts `L0277`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0277Term : pCheckTerm L0277W L0277Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0277TermPos : ∀ x ∈ L0277Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0277Ctx) L0277W_le L0277W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0277Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0277Shape pshapes_len)
    L0277Shape hpos hfoldPS L0277Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0277Bank {x : Fin 6 → ℝ} (hx : x ∈ L0277Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0277TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0278 -/

def L0278Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0278Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0278Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(26619017 : Int), 9999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0278Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 9999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0278Cert : NLICert6 := mkRad2Cert L0278Lo L0278Hi L0278Cq L0278Wq

def L0278W : Fin 6 → PInt := rad2W L0278Cert

theorem L0278W_le : ∀ i, (L0278Cert.wq i).toQ ≤ (L0278W i).toQ := rad2W_le _

theorem L0278W_nonneg : ∀ i, 0 ≤ (L0278Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0278Wq i).toQ := by fin_cases i <;> norm_num [L0278Wq, QR.toQ]
  exact h

theorem L0278Shape : L0278Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0278Hlo : ∀ i, ((L0278Lo i).toQ : ℝ) ≤ ((L0278Cq i).toQ : ℝ) := by
  intro i
  have h : (L0278Lo i).toQ ≤ (L0278Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0278Hhi : ∀ i, ((L0278Cq i).toQ : ℝ) ≤ ((L0278Hi i).toQ : ℝ) := by
  intro i
  have h : (L0278Cq i).toQ ≤ (L0278Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0278Hwlo : ∀ i, ((L0278Cq i).toQ : ℝ) - ((L0278Lo i).toQ : ℝ) ≤ ((L0278Wq i).toQ : ℝ) := by
  intro i
  have h : (L0278Cq i).toQ - (L0278Lo i).toQ ≤ (L0278Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0278Hwhi : ∀ i, ((L0278Hi i).toQ : ℝ) - ((L0278Cq i).toQ : ℝ) ≤ ((L0278Wq i).toQ : ℝ) := by
  intro i
  have h : (L0278Hi i).toQ - (L0278Cq i).toQ ≤ (L0278Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0278Ctx : NLCtx L0278Cert :=
  mkCtx L0278Cert L0278Hlo L0278Hhi L0278Hwlo L0278Hwhi

/-- **The packed terminal accepts `L0278`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0278Term : pCheckTerm L0278W L0278Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0278TermPos : ∀ x ∈ L0278Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0278Ctx) L0278W_le L0278W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0278Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0278Shape pshapes_len)
    L0278Shape hpos hfoldPS L0278Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0278Bank {x : Fin 6 → ℝ} (hx : x ∈ L0278Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0278TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0279 -/

def L0279Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0279Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0279Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(26841051 : Int), 9999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0279Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 9999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0279Cert : NLICert6 := mkRad2Cert L0279Lo L0279Hi L0279Cq L0279Wq

def L0279W : Fin 6 → PInt := rad2W L0279Cert

theorem L0279W_le : ∀ i, (L0279Cert.wq i).toQ ≤ (L0279W i).toQ := rad2W_le _

theorem L0279W_nonneg : ∀ i, 0 ≤ (L0279Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0279Wq i).toQ := by fin_cases i <;> norm_num [L0279Wq, QR.toQ]
  exact h

theorem L0279Shape : L0279Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0279Hlo : ∀ i, ((L0279Lo i).toQ : ℝ) ≤ ((L0279Cq i).toQ : ℝ) := by
  intro i
  have h : (L0279Lo i).toQ ≤ (L0279Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0279Hhi : ∀ i, ((L0279Cq i).toQ : ℝ) ≤ ((L0279Hi i).toQ : ℝ) := by
  intro i
  have h : (L0279Cq i).toQ ≤ (L0279Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0279Hwlo : ∀ i, ((L0279Cq i).toQ : ℝ) - ((L0279Lo i).toQ : ℝ) ≤ ((L0279Wq i).toQ : ℝ) := by
  intro i
  have h : (L0279Cq i).toQ - (L0279Lo i).toQ ≤ (L0279Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0279Hwhi : ∀ i, ((L0279Hi i).toQ : ℝ) - ((L0279Cq i).toQ : ℝ) ≤ ((L0279Wq i).toQ : ℝ) := by
  intro i
  have h : (L0279Hi i).toQ - (L0279Cq i).toQ ≤ (L0279Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0279Ctx : NLCtx L0279Cert :=
  mkCtx L0279Cert L0279Hlo L0279Hhi L0279Hwlo L0279Hwhi

/-- **The packed terminal accepts `L0279`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0279Term : pCheckTerm L0279W L0279Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0279TermPos : ∀ x ∈ L0279Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0279Ctx) L0279W_le L0279W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0279Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0279Shape pshapes_len)
    L0279Shape hpos hfoldPS L0279Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0279Bank {x : Fin 6 → ℝ} (hx : x ∈ L0279Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0279TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0280 -/

def L0280Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0280Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0280Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0280Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0280Cert : NLICert6 := mkRad2Cert L0280Lo L0280Hi L0280Cq L0280Wq

def L0280W : Fin 6 → PInt := rad2W L0280Cert

theorem L0280W_le : ∀ i, (L0280Cert.wq i).toQ ≤ (L0280W i).toQ := rad2W_le _

theorem L0280W_nonneg : ∀ i, 0 ≤ (L0280Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0280Wq i).toQ := by fin_cases i <;> norm_num [L0280Wq, QR.toQ]
  exact h

theorem L0280Shape : L0280Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0280Hlo : ∀ i, ((L0280Lo i).toQ : ℝ) ≤ ((L0280Cq i).toQ : ℝ) := by
  intro i
  have h : (L0280Lo i).toQ ≤ (L0280Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0280Hhi : ∀ i, ((L0280Cq i).toQ : ℝ) ≤ ((L0280Hi i).toQ : ℝ) := by
  intro i
  have h : (L0280Cq i).toQ ≤ (L0280Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0280Hwlo : ∀ i, ((L0280Cq i).toQ : ℝ) - ((L0280Lo i).toQ : ℝ) ≤ ((L0280Wq i).toQ : ℝ) := by
  intro i
  have h : (L0280Cq i).toQ - (L0280Lo i).toQ ≤ (L0280Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0280Hwhi : ∀ i, ((L0280Hi i).toQ : ℝ) - ((L0280Cq i).toQ : ℝ) ≤ ((L0280Wq i).toQ : ℝ) := by
  intro i
  have h : (L0280Hi i).toQ - (L0280Cq i).toQ ≤ (L0280Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0280Ctx : NLCtx L0280Cert :=
  mkCtx L0280Cert L0280Hlo L0280Hhi L0280Hwlo L0280Hwhi

/-- **The packed terminal accepts `L0280`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0280Term : pCheckTerm L0280W L0280Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0280TermPos : ∀ x ∈ L0280Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0280Ctx) L0280W_le L0280W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0280Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0280Shape pshapes_len)
    L0280Shape hpos hfoldPS L0280Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0280Bank {x : Fin 6 → ℝ} (hx : x ∈ L0280Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0280TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0281 -/

def L0281Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0281Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0281Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0281Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0281Cert : NLICert6 := mkRad2Cert L0281Lo L0281Hi L0281Cq L0281Wq

def L0281W : Fin 6 → PInt := rad2W L0281Cert

theorem L0281W_le : ∀ i, (L0281Cert.wq i).toQ ≤ (L0281W i).toQ := rad2W_le _

theorem L0281W_nonneg : ∀ i, 0 ≤ (L0281Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0281Wq i).toQ := by fin_cases i <;> norm_num [L0281Wq, QR.toQ]
  exact h

theorem L0281Shape : L0281Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0281Hlo : ∀ i, ((L0281Lo i).toQ : ℝ) ≤ ((L0281Cq i).toQ : ℝ) := by
  intro i
  have h : (L0281Lo i).toQ ≤ (L0281Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0281Hhi : ∀ i, ((L0281Cq i).toQ : ℝ) ≤ ((L0281Hi i).toQ : ℝ) := by
  intro i
  have h : (L0281Cq i).toQ ≤ (L0281Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0281Hwlo : ∀ i, ((L0281Cq i).toQ : ℝ) - ((L0281Lo i).toQ : ℝ) ≤ ((L0281Wq i).toQ : ℝ) := by
  intro i
  have h : (L0281Cq i).toQ - (L0281Lo i).toQ ≤ (L0281Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0281Hwhi : ∀ i, ((L0281Hi i).toQ : ℝ) - ((L0281Cq i).toQ : ℝ) ≤ ((L0281Wq i).toQ : ℝ) := by
  intro i
  have h : (L0281Hi i).toQ - (L0281Cq i).toQ ≤ (L0281Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0281Ctx : NLCtx L0281Cert :=
  mkCtx L0281Cert L0281Hlo L0281Hhi L0281Hwlo L0281Hwhi

/-- **The packed terminal accepts `L0281`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0281Term : pCheckTerm L0281W L0281Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0281TermPos : ∀ x ∈ L0281Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0281Ctx) L0281W_le L0281W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0281Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0281Shape pshapes_len)
    L0281Shape hpos hfoldPS L0281Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0281Bank {x : Fin 6 → ℝ} (hx : x ∈ L0281Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0281TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0282 -/

def L0282Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0282Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0282Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0282Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0282Cert : NLICert6 := mkRad2Cert L0282Lo L0282Hi L0282Cq L0282Wq

def L0282W : Fin 6 → PInt := rad2W L0282Cert

theorem L0282W_le : ∀ i, (L0282Cert.wq i).toQ ≤ (L0282W i).toQ := rad2W_le _

theorem L0282W_nonneg : ∀ i, 0 ≤ (L0282Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0282Wq i).toQ := by fin_cases i <;> norm_num [L0282Wq, QR.toQ]
  exact h

theorem L0282Shape : L0282Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0282Hlo : ∀ i, ((L0282Lo i).toQ : ℝ) ≤ ((L0282Cq i).toQ : ℝ) := by
  intro i
  have h : (L0282Lo i).toQ ≤ (L0282Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0282Hhi : ∀ i, ((L0282Cq i).toQ : ℝ) ≤ ((L0282Hi i).toQ : ℝ) := by
  intro i
  have h : (L0282Cq i).toQ ≤ (L0282Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0282Hwlo : ∀ i, ((L0282Cq i).toQ : ℝ) - ((L0282Lo i).toQ : ℝ) ≤ ((L0282Wq i).toQ : ℝ) := by
  intro i
  have h : (L0282Cq i).toQ - (L0282Lo i).toQ ≤ (L0282Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0282Hwhi : ∀ i, ((L0282Hi i).toQ : ℝ) - ((L0282Cq i).toQ : ℝ) ≤ ((L0282Wq i).toQ : ℝ) := by
  intro i
  have h : (L0282Hi i).toQ - (L0282Cq i).toQ ≤ (L0282Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0282Ctx : NLCtx L0282Cert :=
  mkCtx L0282Cert L0282Hlo L0282Hhi L0282Hwlo L0282Hwhi

/-- **The packed terminal accepts `L0282`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0282Term : pCheckTerm L0282W L0282Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0282TermPos : ∀ x ∈ L0282Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0282Ctx) L0282W_le L0282W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0282Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0282Shape pshapes_len)
    L0282Shape hpos hfoldPS L0282Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0282Bank {x : Fin 6 → ℝ} (hx : x ∈ L0282Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0282TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0283 -/

def L0283Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0283Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0283Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(26619017 : Int), 9999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0283Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 9999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0283Cert : NLICert6 := mkRad2Cert L0283Lo L0283Hi L0283Cq L0283Wq

def L0283W : Fin 6 → PInt := rad2W L0283Cert

theorem L0283W_le : ∀ i, (L0283Cert.wq i).toQ ≤ (L0283W i).toQ := rad2W_le _

theorem L0283W_nonneg : ∀ i, 0 ≤ (L0283Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0283Wq i).toQ := by fin_cases i <;> norm_num [L0283Wq, QR.toQ]
  exact h

theorem L0283Shape : L0283Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0283Hlo : ∀ i, ((L0283Lo i).toQ : ℝ) ≤ ((L0283Cq i).toQ : ℝ) := by
  intro i
  have h : (L0283Lo i).toQ ≤ (L0283Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0283Hhi : ∀ i, ((L0283Cq i).toQ : ℝ) ≤ ((L0283Hi i).toQ : ℝ) := by
  intro i
  have h : (L0283Cq i).toQ ≤ (L0283Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0283Hwlo : ∀ i, ((L0283Cq i).toQ : ℝ) - ((L0283Lo i).toQ : ℝ) ≤ ((L0283Wq i).toQ : ℝ) := by
  intro i
  have h : (L0283Cq i).toQ - (L0283Lo i).toQ ≤ (L0283Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0283Hwhi : ∀ i, ((L0283Hi i).toQ : ℝ) - ((L0283Cq i).toQ : ℝ) ≤ ((L0283Wq i).toQ : ℝ) := by
  intro i
  have h : (L0283Hi i).toQ - (L0283Cq i).toQ ≤ (L0283Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0283Ctx : NLCtx L0283Cert :=
  mkCtx L0283Cert L0283Hlo L0283Hhi L0283Hwlo L0283Hwhi

/-- **The packed terminal accepts `L0283`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0283Term : pCheckTerm L0283W L0283Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0283TermPos : ∀ x ∈ L0283Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0283Ctx) L0283W_le L0283W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0283Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0283Shape pshapes_len)
    L0283Shape hpos hfoldPS L0283Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0283Bank {x : Fin 6 → ℝ} (hx : x ∈ L0283Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0283TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0284 -/

def L0284Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0284Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0284Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(26619017 : Int), 9999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0284Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 9999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0284Cert : NLICert6 := mkRad2Cert L0284Lo L0284Hi L0284Cq L0284Wq

def L0284W : Fin 6 → PInt := rad2W L0284Cert

theorem L0284W_le : ∀ i, (L0284Cert.wq i).toQ ≤ (L0284W i).toQ := rad2W_le _

theorem L0284W_nonneg : ∀ i, 0 ≤ (L0284Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0284Wq i).toQ := by fin_cases i <;> norm_num [L0284Wq, QR.toQ]
  exact h

theorem L0284Shape : L0284Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0284Hlo : ∀ i, ((L0284Lo i).toQ : ℝ) ≤ ((L0284Cq i).toQ : ℝ) := by
  intro i
  have h : (L0284Lo i).toQ ≤ (L0284Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0284Hhi : ∀ i, ((L0284Cq i).toQ : ℝ) ≤ ((L0284Hi i).toQ : ℝ) := by
  intro i
  have h : (L0284Cq i).toQ ≤ (L0284Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0284Hwlo : ∀ i, ((L0284Cq i).toQ : ℝ) - ((L0284Lo i).toQ : ℝ) ≤ ((L0284Wq i).toQ : ℝ) := by
  intro i
  have h : (L0284Cq i).toQ - (L0284Lo i).toQ ≤ (L0284Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0284Hwhi : ∀ i, ((L0284Hi i).toQ : ℝ) - ((L0284Cq i).toQ : ℝ) ≤ ((L0284Wq i).toQ : ℝ) := by
  intro i
  have h : (L0284Hi i).toQ - (L0284Cq i).toQ ≤ (L0284Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0284Ctx : NLCtx L0284Cert :=
  mkCtx L0284Cert L0284Hlo L0284Hhi L0284Hwlo L0284Hwhi

/-- **The packed terminal accepts `L0284`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0284Term : pCheckTerm L0284W L0284Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0284TermPos : ∀ x ∈ L0284Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0284Ctx) L0284W_le L0284W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0284Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0284Shape pshapes_len)
    L0284Shape hpos hfoldPS L0284Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0284Bank {x : Fin 6 → ℝ} (hx : x ∈ L0284Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0284TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0285 -/

def L0285Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0285Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0285Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(26841051 : Int), 9999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0285Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 9999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0285Cert : NLICert6 := mkRad2Cert L0285Lo L0285Hi L0285Cq L0285Wq

def L0285W : Fin 6 → PInt := rad2W L0285Cert

theorem L0285W_le : ∀ i, (L0285Cert.wq i).toQ ≤ (L0285W i).toQ := rad2W_le _

theorem L0285W_nonneg : ∀ i, 0 ≤ (L0285Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0285Wq i).toQ := by fin_cases i <;> norm_num [L0285Wq, QR.toQ]
  exact h

theorem L0285Shape : L0285Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0285Hlo : ∀ i, ((L0285Lo i).toQ : ℝ) ≤ ((L0285Cq i).toQ : ℝ) := by
  intro i
  have h : (L0285Lo i).toQ ≤ (L0285Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0285Hhi : ∀ i, ((L0285Cq i).toQ : ℝ) ≤ ((L0285Hi i).toQ : ℝ) := by
  intro i
  have h : (L0285Cq i).toQ ≤ (L0285Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0285Hwlo : ∀ i, ((L0285Cq i).toQ : ℝ) - ((L0285Lo i).toQ : ℝ) ≤ ((L0285Wq i).toQ : ℝ) := by
  intro i
  have h : (L0285Cq i).toQ - (L0285Lo i).toQ ≤ (L0285Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0285Hwhi : ∀ i, ((L0285Hi i).toQ : ℝ) - ((L0285Cq i).toQ : ℝ) ≤ ((L0285Wq i).toQ : ℝ) := by
  intro i
  have h : (L0285Hi i).toQ - (L0285Cq i).toQ ≤ (L0285Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0285Ctx : NLCtx L0285Cert :=
  mkCtx L0285Cert L0285Hlo L0285Hhi L0285Hwlo L0285Hwhi

/-- **The packed terminal accepts `L0285`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0285Term : pCheckTerm L0285W L0285Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0285TermPos : ∀ x ∈ L0285Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0285Ctx) L0285W_le L0285W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0285Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0285Shape pshapes_len)
    L0285Shape hpos hfoldPS L0285Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0285Bank {x : Fin 6 → ℝ} (hx : x ∈ L0285Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0285TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0286 -/

def L0286Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0286Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0286Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0286Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0286Cert : NLICert6 := mkRad2Cert L0286Lo L0286Hi L0286Cq L0286Wq

def L0286W : Fin 6 → PInt := rad2W L0286Cert

theorem L0286W_le : ∀ i, (L0286Cert.wq i).toQ ≤ (L0286W i).toQ := rad2W_le _

theorem L0286W_nonneg : ∀ i, 0 ≤ (L0286Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0286Wq i).toQ := by fin_cases i <;> norm_num [L0286Wq, QR.toQ]
  exact h

theorem L0286Shape : L0286Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0286Hlo : ∀ i, ((L0286Lo i).toQ : ℝ) ≤ ((L0286Cq i).toQ : ℝ) := by
  intro i
  have h : (L0286Lo i).toQ ≤ (L0286Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0286Hhi : ∀ i, ((L0286Cq i).toQ : ℝ) ≤ ((L0286Hi i).toQ : ℝ) := by
  intro i
  have h : (L0286Cq i).toQ ≤ (L0286Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0286Hwlo : ∀ i, ((L0286Cq i).toQ : ℝ) - ((L0286Lo i).toQ : ℝ) ≤ ((L0286Wq i).toQ : ℝ) := by
  intro i
  have h : (L0286Cq i).toQ - (L0286Lo i).toQ ≤ (L0286Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0286Hwhi : ∀ i, ((L0286Hi i).toQ : ℝ) - ((L0286Cq i).toQ : ℝ) ≤ ((L0286Wq i).toQ : ℝ) := by
  intro i
  have h : (L0286Hi i).toQ - (L0286Cq i).toQ ≤ (L0286Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0286Ctx : NLCtx L0286Cert :=
  mkCtx L0286Cert L0286Hlo L0286Hhi L0286Hwlo L0286Hwhi

/-- **The packed terminal accepts `L0286`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0286Term : pCheckTerm L0286W L0286Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0286TermPos : ∀ x ∈ L0286Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0286Ctx) L0286W_le L0286W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0286Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0286Shape pshapes_len)
    L0286Shape hpos hfoldPS L0286Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0286Bank {x : Fin 6 → ℝ} (hx : x ∈ L0286Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0286TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0287 -/

def L0287Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0287Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0287Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0287Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0287Cert : NLICert6 := mkRad2Cert L0287Lo L0287Hi L0287Cq L0287Wq

def L0287W : Fin 6 → PInt := rad2W L0287Cert

theorem L0287W_le : ∀ i, (L0287Cert.wq i).toQ ≤ (L0287W i).toQ := rad2W_le _

theorem L0287W_nonneg : ∀ i, 0 ≤ (L0287Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0287Wq i).toQ := by fin_cases i <;> norm_num [L0287Wq, QR.toQ]
  exact h

theorem L0287Shape : L0287Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0287Hlo : ∀ i, ((L0287Lo i).toQ : ℝ) ≤ ((L0287Cq i).toQ : ℝ) := by
  intro i
  have h : (L0287Lo i).toQ ≤ (L0287Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0287Hhi : ∀ i, ((L0287Cq i).toQ : ℝ) ≤ ((L0287Hi i).toQ : ℝ) := by
  intro i
  have h : (L0287Cq i).toQ ≤ (L0287Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0287Hwlo : ∀ i, ((L0287Cq i).toQ : ℝ) - ((L0287Lo i).toQ : ℝ) ≤ ((L0287Wq i).toQ : ℝ) := by
  intro i
  have h : (L0287Cq i).toQ - (L0287Lo i).toQ ≤ (L0287Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0287Hwhi : ∀ i, ((L0287Hi i).toQ : ℝ) - ((L0287Cq i).toQ : ℝ) ≤ ((L0287Wq i).toQ : ℝ) := by
  intro i
  have h : (L0287Hi i).toQ - (L0287Cq i).toQ ≤ (L0287Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0287Ctx : NLCtx L0287Cert :=
  mkCtx L0287Cert L0287Hlo L0287Hhi L0287Hwlo L0287Hwhi

/-- **The packed terminal accepts `L0287`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0287Term : pCheckTerm L0287W L0287Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0287TermPos : ∀ x ∈ L0287Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0287Ctx) L0287W_le L0287W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0287Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0287Shape pshapes_len)
    L0287Shape hpos hfoldPS L0287Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0287Bank {x : Fin 6 → ℝ} (hx : x ∈ L0287Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0287TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
