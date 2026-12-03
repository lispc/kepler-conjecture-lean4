/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_001 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0016 -/

def L0016Lo : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0016Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0016Cq : Fin 6 → QR := ![⟨(407271 : Int), 159999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0016Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0016Cert : NLICert6 := mkRad2Cert L0016Lo L0016Hi L0016Cq L0016Wq

def L0016W : Fin 6 → PInt := rad2W L0016Cert

theorem L0016W_le : ∀ i, (L0016Cert.wq i).toQ ≤ (L0016W i).toQ := rad2W_le _

theorem L0016W_nonneg : ∀ i, 0 ≤ (L0016Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0016Wq i).toQ := by fin_cases i <;> norm_num [L0016Wq, QR.toQ]
  exact h

theorem L0016Shape : L0016Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0016Hlo : ∀ i, ((L0016Lo i).toQ : ℝ) ≤ ((L0016Cq i).toQ : ℝ) := by
  intro i
  have h : (L0016Lo i).toQ ≤ (L0016Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0016Hhi : ∀ i, ((L0016Cq i).toQ : ℝ) ≤ ((L0016Hi i).toQ : ℝ) := by
  intro i
  have h : (L0016Cq i).toQ ≤ (L0016Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0016Hwlo : ∀ i, ((L0016Cq i).toQ : ℝ) - ((L0016Lo i).toQ : ℝ) ≤ ((L0016Wq i).toQ : ℝ) := by
  intro i
  have h : (L0016Cq i).toQ - (L0016Lo i).toQ ≤ (L0016Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0016Hwhi : ∀ i, ((L0016Hi i).toQ : ℝ) - ((L0016Cq i).toQ : ℝ) ≤ ((L0016Wq i).toQ : ℝ) := by
  intro i
  have h : (L0016Hi i).toQ - (L0016Cq i).toQ ≤ (L0016Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0016Ctx : NLCtx L0016Cert :=
  mkCtx L0016Cert L0016Hlo L0016Hhi L0016Hwlo L0016Hwhi

/-- **The packed terminal accepts `L0016`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0016Term : pCheckTerm L0016W L0016Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0016TermPos : ∀ x ∈ L0016Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0016Ctx) L0016W_le L0016W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0016Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0016Shape pshapes_len)
    L0016Shape hpos hfoldPS L0016Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0016Bank {x : Fin 6 → ℝ} (hx : x ∈ L0016Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0016TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0017 -/

def L0017Lo : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0017Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0017Cq : Fin 6 → QR := ![⟨(407271 : Int), 159999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0017Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0017Cert : NLICert6 := mkRad2Cert L0017Lo L0017Hi L0017Cq L0017Wq

def L0017W : Fin 6 → PInt := rad2W L0017Cert

theorem L0017W_le : ∀ i, (L0017Cert.wq i).toQ ≤ (L0017W i).toQ := rad2W_le _

theorem L0017W_nonneg : ∀ i, 0 ≤ (L0017Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0017Wq i).toQ := by fin_cases i <;> norm_num [L0017Wq, QR.toQ]
  exact h

theorem L0017Shape : L0017Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0017Hlo : ∀ i, ((L0017Lo i).toQ : ℝ) ≤ ((L0017Cq i).toQ : ℝ) := by
  intro i
  have h : (L0017Lo i).toQ ≤ (L0017Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0017Hhi : ∀ i, ((L0017Cq i).toQ : ℝ) ≤ ((L0017Hi i).toQ : ℝ) := by
  intro i
  have h : (L0017Cq i).toQ ≤ (L0017Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0017Hwlo : ∀ i, ((L0017Cq i).toQ : ℝ) - ((L0017Lo i).toQ : ℝ) ≤ ((L0017Wq i).toQ : ℝ) := by
  intro i
  have h : (L0017Cq i).toQ - (L0017Lo i).toQ ≤ (L0017Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0017Hwhi : ∀ i, ((L0017Hi i).toQ : ℝ) - ((L0017Cq i).toQ : ℝ) ≤ ((L0017Wq i).toQ : ℝ) := by
  intro i
  have h : (L0017Hi i).toQ - (L0017Cq i).toQ ≤ (L0017Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0017Ctx : NLCtx L0017Cert :=
  mkCtx L0017Cert L0017Hlo L0017Hhi L0017Hwlo L0017Hwhi

/-- **The packed terminal accepts `L0017`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0017Term : pCheckTerm L0017W L0017Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0017TermPos : ∀ x ∈ L0017Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0017Ctx) L0017W_le L0017W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0017Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0017Shape pshapes_len)
    L0017Shape hpos hfoldPS L0017Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0017Bank {x : Fin 6 → ℝ} (hx : x ∈ L0017Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0017TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0018 -/

def L0018Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0018Hi : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0018Cq : Fin 6 → QR := ![⟨(16141 : Int), 6399⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0018Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0018Cert : NLICert6 := mkRad2Cert L0018Lo L0018Hi L0018Cq L0018Wq

def L0018W : Fin 6 → PInt := rad2W L0018Cert

theorem L0018W_le : ∀ i, (L0018Cert.wq i).toQ ≤ (L0018W i).toQ := rad2W_le _

theorem L0018W_nonneg : ∀ i, 0 ≤ (L0018Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0018Wq i).toQ := by fin_cases i <;> norm_num [L0018Wq, QR.toQ]
  exact h

theorem L0018Shape : L0018Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0018Hlo : ∀ i, ((L0018Lo i).toQ : ℝ) ≤ ((L0018Cq i).toQ : ℝ) := by
  intro i
  have h : (L0018Lo i).toQ ≤ (L0018Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0018Hhi : ∀ i, ((L0018Cq i).toQ : ℝ) ≤ ((L0018Hi i).toQ : ℝ) := by
  intro i
  have h : (L0018Cq i).toQ ≤ (L0018Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0018Hwlo : ∀ i, ((L0018Cq i).toQ : ℝ) - ((L0018Lo i).toQ : ℝ) ≤ ((L0018Wq i).toQ : ℝ) := by
  intro i
  have h : (L0018Cq i).toQ - (L0018Lo i).toQ ≤ (L0018Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0018Hwhi : ∀ i, ((L0018Hi i).toQ : ℝ) - ((L0018Cq i).toQ : ℝ) ≤ ((L0018Wq i).toQ : ℝ) := by
  intro i
  have h : (L0018Hi i).toQ - (L0018Cq i).toQ ≤ (L0018Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0018Ctx : NLCtx L0018Cert :=
  mkCtx L0018Cert L0018Hlo L0018Hhi L0018Hwlo L0018Hwhi

/-- **The packed terminal accepts `L0018`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0018Term : pCheckTerm L0018W L0018Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0018TermPos : ∀ x ∈ L0018Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0018Ctx) L0018W_le L0018W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0018Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0018Shape pshapes_len)
    L0018Shape hpos hfoldPS L0018Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0018Bank {x : Fin 6 → ℝ} (hx : x ∈ L0018Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0018TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0019 -/

def L0019Lo : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0019Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0019Cq : Fin 6 → QR := ![⟨(407271 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0019Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0019Cert : NLICert6 := mkRad2Cert L0019Lo L0019Hi L0019Cq L0019Wq

def L0019W : Fin 6 → PInt := rad2W L0019Cert

theorem L0019W_le : ∀ i, (L0019Cert.wq i).toQ ≤ (L0019W i).toQ := rad2W_le _

theorem L0019W_nonneg : ∀ i, 0 ≤ (L0019Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0019Wq i).toQ := by fin_cases i <;> norm_num [L0019Wq, QR.toQ]
  exact h

theorem L0019Shape : L0019Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0019Hlo : ∀ i, ((L0019Lo i).toQ : ℝ) ≤ ((L0019Cq i).toQ : ℝ) := by
  intro i
  have h : (L0019Lo i).toQ ≤ (L0019Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0019Hhi : ∀ i, ((L0019Cq i).toQ : ℝ) ≤ ((L0019Hi i).toQ : ℝ) := by
  intro i
  have h : (L0019Cq i).toQ ≤ (L0019Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0019Hwlo : ∀ i, ((L0019Cq i).toQ : ℝ) - ((L0019Lo i).toQ : ℝ) ≤ ((L0019Wq i).toQ : ℝ) := by
  intro i
  have h : (L0019Cq i).toQ - (L0019Lo i).toQ ≤ (L0019Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0019Hwhi : ∀ i, ((L0019Hi i).toQ : ℝ) - ((L0019Cq i).toQ : ℝ) ≤ ((L0019Wq i).toQ : ℝ) := by
  intro i
  have h : (L0019Hi i).toQ - (L0019Cq i).toQ ≤ (L0019Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0019Ctx : NLCtx L0019Cert :=
  mkCtx L0019Cert L0019Hlo L0019Hhi L0019Hwlo L0019Hwhi

/-- **The packed terminal accepts `L0019`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0019Term : pCheckTerm L0019W L0019Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0019TermPos : ∀ x ∈ L0019Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0019Ctx) L0019W_le L0019W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0019Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0019Shape pshapes_len)
    L0019Shape hpos hfoldPS L0019Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0019Bank {x : Fin 6 → ℝ} (hx : x ∈ L0019Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0019TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0020 -/

def L0020Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0020Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0020Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0020Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0020Cert : NLICert6 := mkRad2Cert L0020Lo L0020Hi L0020Cq L0020Wq

def L0020W : Fin 6 → PInt := rad2W L0020Cert

theorem L0020W_le : ∀ i, (L0020Cert.wq i).toQ ≤ (L0020W i).toQ := rad2W_le _

theorem L0020W_nonneg : ∀ i, 0 ≤ (L0020Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0020Wq i).toQ := by fin_cases i <;> norm_num [L0020Wq, QR.toQ]
  exact h

theorem L0020Shape : L0020Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0020Hlo : ∀ i, ((L0020Lo i).toQ : ℝ) ≤ ((L0020Cq i).toQ : ℝ) := by
  intro i
  have h : (L0020Lo i).toQ ≤ (L0020Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0020Hhi : ∀ i, ((L0020Cq i).toQ : ℝ) ≤ ((L0020Hi i).toQ : ℝ) := by
  intro i
  have h : (L0020Cq i).toQ ≤ (L0020Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0020Hwlo : ∀ i, ((L0020Cq i).toQ : ℝ) - ((L0020Lo i).toQ : ℝ) ≤ ((L0020Wq i).toQ : ℝ) := by
  intro i
  have h : (L0020Cq i).toQ - (L0020Lo i).toQ ≤ (L0020Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0020Hwhi : ∀ i, ((L0020Hi i).toQ : ℝ) - ((L0020Cq i).toQ : ℝ) ≤ ((L0020Wq i).toQ : ℝ) := by
  intro i
  have h : (L0020Hi i).toQ - (L0020Cq i).toQ ≤ (L0020Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0020Ctx : NLCtx L0020Cert :=
  mkCtx L0020Cert L0020Hlo L0020Hhi L0020Hwlo L0020Hwhi

/-- **The packed terminal accepts `L0020`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0020Term : pCheckTerm L0020W L0020Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0020TermPos : ∀ x ∈ L0020Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0020Ctx) L0020W_le L0020W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0020Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0020Shape pshapes_len)
    L0020Shape hpos hfoldPS L0020Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0020Bank {x : Fin 6 → ℝ} (hx : x ∈ L0020Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0020TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0021 -/

def L0021Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0021Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0021Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0021Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0021Cert : NLICert6 := mkRad2Cert L0021Lo L0021Hi L0021Cq L0021Wq

def L0021W : Fin 6 → PInt := rad2W L0021Cert

theorem L0021W_le : ∀ i, (L0021Cert.wq i).toQ ≤ (L0021W i).toQ := rad2W_le _

theorem L0021W_nonneg : ∀ i, 0 ≤ (L0021Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0021Wq i).toQ := by fin_cases i <;> norm_num [L0021Wq, QR.toQ]
  exact h

theorem L0021Shape : L0021Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0021Hlo : ∀ i, ((L0021Lo i).toQ : ℝ) ≤ ((L0021Cq i).toQ : ℝ) := by
  intro i
  have h : (L0021Lo i).toQ ≤ (L0021Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0021Hhi : ∀ i, ((L0021Cq i).toQ : ℝ) ≤ ((L0021Hi i).toQ : ℝ) := by
  intro i
  have h : (L0021Cq i).toQ ≤ (L0021Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0021Hwlo : ∀ i, ((L0021Cq i).toQ : ℝ) - ((L0021Lo i).toQ : ℝ) ≤ ((L0021Wq i).toQ : ℝ) := by
  intro i
  have h : (L0021Cq i).toQ - (L0021Lo i).toQ ≤ (L0021Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0021Hwhi : ∀ i, ((L0021Hi i).toQ : ℝ) - ((L0021Cq i).toQ : ℝ) ≤ ((L0021Wq i).toQ : ℝ) := by
  intro i
  have h : (L0021Hi i).toQ - (L0021Cq i).toQ ≤ (L0021Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0021Ctx : NLCtx L0021Cert :=
  mkCtx L0021Cert L0021Hlo L0021Hhi L0021Hwlo L0021Hwhi

/-- **The packed terminal accepts `L0021`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0021Term : pCheckTerm L0021W L0021Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0021TermPos : ∀ x ∈ L0021Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0021Ctx) L0021W_le L0021W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0021Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0021Shape pshapes_len)
    L0021Shape hpos hfoldPS L0021Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0021Bank {x : Fin 6 → ℝ} (hx : x ∈ L0021Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0021TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0022 -/

def L0022Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0022Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0022Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0022Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0022Cert : NLICert6 := mkRad2Cert L0022Lo L0022Hi L0022Cq L0022Wq

def L0022W : Fin 6 → PInt := rad2W L0022Cert

theorem L0022W_le : ∀ i, (L0022Cert.wq i).toQ ≤ (L0022W i).toQ := rad2W_le _

theorem L0022W_nonneg : ∀ i, 0 ≤ (L0022Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0022Wq i).toQ := by fin_cases i <;> norm_num [L0022Wq, QR.toQ]
  exact h

theorem L0022Shape : L0022Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0022Hlo : ∀ i, ((L0022Lo i).toQ : ℝ) ≤ ((L0022Cq i).toQ : ℝ) := by
  intro i
  have h : (L0022Lo i).toQ ≤ (L0022Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0022Hhi : ∀ i, ((L0022Cq i).toQ : ℝ) ≤ ((L0022Hi i).toQ : ℝ) := by
  intro i
  have h : (L0022Cq i).toQ ≤ (L0022Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0022Hwlo : ∀ i, ((L0022Cq i).toQ : ℝ) - ((L0022Lo i).toQ : ℝ) ≤ ((L0022Wq i).toQ : ℝ) := by
  intro i
  have h : (L0022Cq i).toQ - (L0022Lo i).toQ ≤ (L0022Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0022Hwhi : ∀ i, ((L0022Hi i).toQ : ℝ) - ((L0022Cq i).toQ : ℝ) ≤ ((L0022Wq i).toQ : ℝ) := by
  intro i
  have h : (L0022Hi i).toQ - (L0022Cq i).toQ ≤ (L0022Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0022Ctx : NLCtx L0022Cert :=
  mkCtx L0022Cert L0022Hlo L0022Hhi L0022Hwlo L0022Hwhi

/-- **The packed terminal accepts `L0022`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0022Term : pCheckTerm L0022W L0022Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0022TermPos : ∀ x ∈ L0022Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0022Ctx) L0022W_le L0022W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0022Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0022Shape pshapes_len)
    L0022Shape hpos hfoldPS L0022Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0022Bank {x : Fin 6 → ℝ} (hx : x ∈ L0022Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0022TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0023 -/

def L0023Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0023Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0023Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0023Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0023Cert : NLICert6 := mkRad2Cert L0023Lo L0023Hi L0023Cq L0023Wq

def L0023W : Fin 6 → PInt := rad2W L0023Cert

theorem L0023W_le : ∀ i, (L0023Cert.wq i).toQ ≤ (L0023W i).toQ := rad2W_le _

theorem L0023W_nonneg : ∀ i, 0 ≤ (L0023Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0023Wq i).toQ := by fin_cases i <;> norm_num [L0023Wq, QR.toQ]
  exact h

theorem L0023Shape : L0023Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0023Hlo : ∀ i, ((L0023Lo i).toQ : ℝ) ≤ ((L0023Cq i).toQ : ℝ) := by
  intro i
  have h : (L0023Lo i).toQ ≤ (L0023Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0023Hhi : ∀ i, ((L0023Cq i).toQ : ℝ) ≤ ((L0023Hi i).toQ : ℝ) := by
  intro i
  have h : (L0023Cq i).toQ ≤ (L0023Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0023Hwlo : ∀ i, ((L0023Cq i).toQ : ℝ) - ((L0023Lo i).toQ : ℝ) ≤ ((L0023Wq i).toQ : ℝ) := by
  intro i
  have h : (L0023Cq i).toQ - (L0023Lo i).toQ ≤ (L0023Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0023Hwhi : ∀ i, ((L0023Hi i).toQ : ℝ) - ((L0023Cq i).toQ : ℝ) ≤ ((L0023Wq i).toQ : ℝ) := by
  intro i
  have h : (L0023Hi i).toQ - (L0023Cq i).toQ ≤ (L0023Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0023Ctx : NLCtx L0023Cert :=
  mkCtx L0023Cert L0023Hlo L0023Hhi L0023Hwlo L0023Hwhi

/-- **The packed terminal accepts `L0023`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0023Term : pCheckTerm L0023W L0023Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0023TermPos : ∀ x ∈ L0023Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0023Ctx) L0023W_le L0023W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0023Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0023Shape pshapes_len)
    L0023Shape hpos hfoldPS L0023Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0023Bank {x : Fin 6 → ℝ} (hx : x ∈ L0023Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0023TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0024 -/

def L0024Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0024Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0024Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0024Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0024Cert : NLICert6 := mkRad2Cert L0024Lo L0024Hi L0024Cq L0024Wq

def L0024W : Fin 6 → PInt := rad2W L0024Cert

theorem L0024W_le : ∀ i, (L0024Cert.wq i).toQ ≤ (L0024W i).toQ := rad2W_le _

theorem L0024W_nonneg : ∀ i, 0 ≤ (L0024Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0024Wq i).toQ := by fin_cases i <;> norm_num [L0024Wq, QR.toQ]
  exact h

theorem L0024Shape : L0024Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0024Hlo : ∀ i, ((L0024Lo i).toQ : ℝ) ≤ ((L0024Cq i).toQ : ℝ) := by
  intro i
  have h : (L0024Lo i).toQ ≤ (L0024Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0024Hhi : ∀ i, ((L0024Cq i).toQ : ℝ) ≤ ((L0024Hi i).toQ : ℝ) := by
  intro i
  have h : (L0024Cq i).toQ ≤ (L0024Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0024Hwlo : ∀ i, ((L0024Cq i).toQ : ℝ) - ((L0024Lo i).toQ : ℝ) ≤ ((L0024Wq i).toQ : ℝ) := by
  intro i
  have h : (L0024Cq i).toQ - (L0024Lo i).toQ ≤ (L0024Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0024Hwhi : ∀ i, ((L0024Hi i).toQ : ℝ) - ((L0024Cq i).toQ : ℝ) ≤ ((L0024Wq i).toQ : ℝ) := by
  intro i
  have h : (L0024Hi i).toQ - (L0024Cq i).toQ ≤ (L0024Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0024Ctx : NLCtx L0024Cert :=
  mkCtx L0024Cert L0024Hlo L0024Hhi L0024Hwlo L0024Hwhi

/-- **The packed terminal accepts `L0024`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0024Term : pCheckTerm L0024W L0024Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0024TermPos : ∀ x ∈ L0024Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0024Ctx) L0024W_le L0024W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0024Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0024Shape pshapes_len)
    L0024Shape hpos hfoldPS L0024Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0024Bank {x : Fin 6 → ℝ} (hx : x ∈ L0024Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0024TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0025 -/

def L0025Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0025Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0025Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0025Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0025Cert : NLICert6 := mkRad2Cert L0025Lo L0025Hi L0025Cq L0025Wq

def L0025W : Fin 6 → PInt := rad2W L0025Cert

theorem L0025W_le : ∀ i, (L0025Cert.wq i).toQ ≤ (L0025W i).toQ := rad2W_le _

theorem L0025W_nonneg : ∀ i, 0 ≤ (L0025Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0025Wq i).toQ := by fin_cases i <;> norm_num [L0025Wq, QR.toQ]
  exact h

theorem L0025Shape : L0025Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0025Hlo : ∀ i, ((L0025Lo i).toQ : ℝ) ≤ ((L0025Cq i).toQ : ℝ) := by
  intro i
  have h : (L0025Lo i).toQ ≤ (L0025Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0025Hhi : ∀ i, ((L0025Cq i).toQ : ℝ) ≤ ((L0025Hi i).toQ : ℝ) := by
  intro i
  have h : (L0025Cq i).toQ ≤ (L0025Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0025Hwlo : ∀ i, ((L0025Cq i).toQ : ℝ) - ((L0025Lo i).toQ : ℝ) ≤ ((L0025Wq i).toQ : ℝ) := by
  intro i
  have h : (L0025Cq i).toQ - (L0025Lo i).toQ ≤ (L0025Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0025Hwhi : ∀ i, ((L0025Hi i).toQ : ℝ) - ((L0025Cq i).toQ : ℝ) ≤ ((L0025Wq i).toQ : ℝ) := by
  intro i
  have h : (L0025Hi i).toQ - (L0025Cq i).toQ ≤ (L0025Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0025Ctx : NLCtx L0025Cert :=
  mkCtx L0025Cert L0025Hlo L0025Hhi L0025Hwlo L0025Hwhi

/-- **The packed terminal accepts `L0025`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0025Term : pCheckTerm L0025W L0025Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0025TermPos : ∀ x ∈ L0025Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0025Ctx) L0025W_le L0025W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0025Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0025Shape pshapes_len)
    L0025Shape hpos hfoldPS L0025Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0025Bank {x : Fin 6 → ℝ} (hx : x ∈ L0025Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0025TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0026 -/

def L0026Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0026Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0026Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0026Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0026Cert : NLICert6 := mkRad2Cert L0026Lo L0026Hi L0026Cq L0026Wq

def L0026W : Fin 6 → PInt := rad2W L0026Cert

theorem L0026W_le : ∀ i, (L0026Cert.wq i).toQ ≤ (L0026W i).toQ := rad2W_le _

theorem L0026W_nonneg : ∀ i, 0 ≤ (L0026Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0026Wq i).toQ := by fin_cases i <;> norm_num [L0026Wq, QR.toQ]
  exact h

theorem L0026Shape : L0026Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0026Hlo : ∀ i, ((L0026Lo i).toQ : ℝ) ≤ ((L0026Cq i).toQ : ℝ) := by
  intro i
  have h : (L0026Lo i).toQ ≤ (L0026Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0026Hhi : ∀ i, ((L0026Cq i).toQ : ℝ) ≤ ((L0026Hi i).toQ : ℝ) := by
  intro i
  have h : (L0026Cq i).toQ ≤ (L0026Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0026Hwlo : ∀ i, ((L0026Cq i).toQ : ℝ) - ((L0026Lo i).toQ : ℝ) ≤ ((L0026Wq i).toQ : ℝ) := by
  intro i
  have h : (L0026Cq i).toQ - (L0026Lo i).toQ ≤ (L0026Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0026Hwhi : ∀ i, ((L0026Hi i).toQ : ℝ) - ((L0026Cq i).toQ : ℝ) ≤ ((L0026Wq i).toQ : ℝ) := by
  intro i
  have h : (L0026Hi i).toQ - (L0026Cq i).toQ ≤ (L0026Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0026Ctx : NLCtx L0026Cert :=
  mkCtx L0026Cert L0026Hlo L0026Hhi L0026Hwlo L0026Hwhi

/-- **The packed terminal accepts `L0026`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0026Term : pCheckTerm L0026W L0026Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0026TermPos : ∀ x ∈ L0026Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0026Ctx) L0026W_le L0026W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0026Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0026Shape pshapes_len)
    L0026Shape hpos hfoldPS L0026Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0026Bank {x : Fin 6 → ℝ} (hx : x ∈ L0026Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0026TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0027 -/

def L0027Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0027Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0027Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0027Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0027Cert : NLICert6 := mkRad2Cert L0027Lo L0027Hi L0027Cq L0027Wq

def L0027W : Fin 6 → PInt := rad2W L0027Cert

theorem L0027W_le : ∀ i, (L0027Cert.wq i).toQ ≤ (L0027W i).toQ := rad2W_le _

theorem L0027W_nonneg : ∀ i, 0 ≤ (L0027Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0027Wq i).toQ := by fin_cases i <;> norm_num [L0027Wq, QR.toQ]
  exact h

theorem L0027Shape : L0027Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0027Hlo : ∀ i, ((L0027Lo i).toQ : ℝ) ≤ ((L0027Cq i).toQ : ℝ) := by
  intro i
  have h : (L0027Lo i).toQ ≤ (L0027Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0027Hhi : ∀ i, ((L0027Cq i).toQ : ℝ) ≤ ((L0027Hi i).toQ : ℝ) := by
  intro i
  have h : (L0027Cq i).toQ ≤ (L0027Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0027Hwlo : ∀ i, ((L0027Cq i).toQ : ℝ) - ((L0027Lo i).toQ : ℝ) ≤ ((L0027Wq i).toQ : ℝ) := by
  intro i
  have h : (L0027Cq i).toQ - (L0027Lo i).toQ ≤ (L0027Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0027Hwhi : ∀ i, ((L0027Hi i).toQ : ℝ) - ((L0027Cq i).toQ : ℝ) ≤ ((L0027Wq i).toQ : ℝ) := by
  intro i
  have h : (L0027Hi i).toQ - (L0027Cq i).toQ ≤ (L0027Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0027Ctx : NLCtx L0027Cert :=
  mkCtx L0027Cert L0027Hlo L0027Hhi L0027Hwlo L0027Hwhi

/-- **The packed terminal accepts `L0027`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0027Term : pCheckTerm L0027W L0027Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0027TermPos : ∀ x ∈ L0027Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0027Ctx) L0027W_le L0027W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0027Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0027Shape pshapes_len)
    L0027Shape hpos hfoldPS L0027Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0027Bank {x : Fin 6 → ℝ} (hx : x ∈ L0027Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0027TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0028 -/

def L0028Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0028Hi : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0028Cq : Fin 6 → QR := ![⟨(16141 : Int), 6399⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0028Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0028Cert : NLICert6 := mkRad2Cert L0028Lo L0028Hi L0028Cq L0028Wq

def L0028W : Fin 6 → PInt := rad2W L0028Cert

theorem L0028W_le : ∀ i, (L0028Cert.wq i).toQ ≤ (L0028W i).toQ := rad2W_le _

theorem L0028W_nonneg : ∀ i, 0 ≤ (L0028Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0028Wq i).toQ := by fin_cases i <;> norm_num [L0028Wq, QR.toQ]
  exact h

theorem L0028Shape : L0028Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0028Hlo : ∀ i, ((L0028Lo i).toQ : ℝ) ≤ ((L0028Cq i).toQ : ℝ) := by
  intro i
  have h : (L0028Lo i).toQ ≤ (L0028Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0028Hhi : ∀ i, ((L0028Cq i).toQ : ℝ) ≤ ((L0028Hi i).toQ : ℝ) := by
  intro i
  have h : (L0028Cq i).toQ ≤ (L0028Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0028Hwlo : ∀ i, ((L0028Cq i).toQ : ℝ) - ((L0028Lo i).toQ : ℝ) ≤ ((L0028Wq i).toQ : ℝ) := by
  intro i
  have h : (L0028Cq i).toQ - (L0028Lo i).toQ ≤ (L0028Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0028Hwhi : ∀ i, ((L0028Hi i).toQ : ℝ) - ((L0028Cq i).toQ : ℝ) ≤ ((L0028Wq i).toQ : ℝ) := by
  intro i
  have h : (L0028Hi i).toQ - (L0028Cq i).toQ ≤ (L0028Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0028Ctx : NLCtx L0028Cert :=
  mkCtx L0028Cert L0028Hlo L0028Hhi L0028Hwlo L0028Hwhi

/-- **The packed terminal accepts `L0028`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0028Term : pCheckTerm L0028W L0028Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0028TermPos : ∀ x ∈ L0028Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0028Ctx) L0028W_le L0028W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0028Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0028Shape pshapes_len)
    L0028Shape hpos hfoldPS L0028Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0028Bank {x : Fin 6 → ℝ} (hx : x ∈ L0028Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0028TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0029 -/

def L0029Lo : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0029Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0029Cq : Fin 6 → QR := ![⟨(407271 : Int), 159999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0029Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0029Cert : NLICert6 := mkRad2Cert L0029Lo L0029Hi L0029Cq L0029Wq

def L0029W : Fin 6 → PInt := rad2W L0029Cert

theorem L0029W_le : ∀ i, (L0029Cert.wq i).toQ ≤ (L0029W i).toQ := rad2W_le _

theorem L0029W_nonneg : ∀ i, 0 ≤ (L0029Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0029Wq i).toQ := by fin_cases i <;> norm_num [L0029Wq, QR.toQ]
  exact h

theorem L0029Shape : L0029Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0029Hlo : ∀ i, ((L0029Lo i).toQ : ℝ) ≤ ((L0029Cq i).toQ : ℝ) := by
  intro i
  have h : (L0029Lo i).toQ ≤ (L0029Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0029Hhi : ∀ i, ((L0029Cq i).toQ : ℝ) ≤ ((L0029Hi i).toQ : ℝ) := by
  intro i
  have h : (L0029Cq i).toQ ≤ (L0029Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0029Hwlo : ∀ i, ((L0029Cq i).toQ : ℝ) - ((L0029Lo i).toQ : ℝ) ≤ ((L0029Wq i).toQ : ℝ) := by
  intro i
  have h : (L0029Cq i).toQ - (L0029Lo i).toQ ≤ (L0029Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0029Hwhi : ∀ i, ((L0029Hi i).toQ : ℝ) - ((L0029Cq i).toQ : ℝ) ≤ ((L0029Wq i).toQ : ℝ) := by
  intro i
  have h : (L0029Hi i).toQ - (L0029Cq i).toQ ≤ (L0029Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0029Ctx : NLCtx L0029Cert :=
  mkCtx L0029Cert L0029Hlo L0029Hhi L0029Hwlo L0029Hwhi

/-- **The packed terminal accepts `L0029`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0029Term : pCheckTerm L0029W L0029Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0029TermPos : ∀ x ∈ L0029Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0029Ctx) L0029W_le L0029W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0029Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0029Shape pshapes_len)
    L0029Shape hpos hfoldPS L0029Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0029Bank {x : Fin 6 → ℝ} (hx : x ∈ L0029Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0029TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0030 -/

def L0030Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0030Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0030Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0030Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0030Cert : NLICert6 := mkRad2Cert L0030Lo L0030Hi L0030Cq L0030Wq

def L0030W : Fin 6 → PInt := rad2W L0030Cert

theorem L0030W_le : ∀ i, (L0030Cert.wq i).toQ ≤ (L0030W i).toQ := rad2W_le _

theorem L0030W_nonneg : ∀ i, 0 ≤ (L0030Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0030Wq i).toQ := by fin_cases i <;> norm_num [L0030Wq, QR.toQ]
  exact h

theorem L0030Shape : L0030Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0030Hlo : ∀ i, ((L0030Lo i).toQ : ℝ) ≤ ((L0030Cq i).toQ : ℝ) := by
  intro i
  have h : (L0030Lo i).toQ ≤ (L0030Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0030Hhi : ∀ i, ((L0030Cq i).toQ : ℝ) ≤ ((L0030Hi i).toQ : ℝ) := by
  intro i
  have h : (L0030Cq i).toQ ≤ (L0030Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0030Hwlo : ∀ i, ((L0030Cq i).toQ : ℝ) - ((L0030Lo i).toQ : ℝ) ≤ ((L0030Wq i).toQ : ℝ) := by
  intro i
  have h : (L0030Cq i).toQ - (L0030Lo i).toQ ≤ (L0030Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0030Hwhi : ∀ i, ((L0030Hi i).toQ : ℝ) - ((L0030Cq i).toQ : ℝ) ≤ ((L0030Wq i).toQ : ℝ) := by
  intro i
  have h : (L0030Hi i).toQ - (L0030Cq i).toQ ≤ (L0030Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0030Ctx : NLCtx L0030Cert :=
  mkCtx L0030Cert L0030Hlo L0030Hhi L0030Hwlo L0030Hwhi

/-- **The packed terminal accepts `L0030`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0030Term : pCheckTerm L0030W L0030Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0030TermPos : ∀ x ∈ L0030Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0030Ctx) L0030W_le L0030W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0030Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0030Shape pshapes_len)
    L0030Shape hpos hfoldPS L0030Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0030Bank {x : Fin 6 → ℝ} (hx : x ∈ L0030Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0030TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0031 -/

def L0031Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0031Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0031Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0031Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0031Cert : NLICert6 := mkRad2Cert L0031Lo L0031Hi L0031Cq L0031Wq

def L0031W : Fin 6 → PInt := rad2W L0031Cert

theorem L0031W_le : ∀ i, (L0031Cert.wq i).toQ ≤ (L0031W i).toQ := rad2W_le _

theorem L0031W_nonneg : ∀ i, 0 ≤ (L0031Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0031Wq i).toQ := by fin_cases i <;> norm_num [L0031Wq, QR.toQ]
  exact h

theorem L0031Shape : L0031Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0031Hlo : ∀ i, ((L0031Lo i).toQ : ℝ) ≤ ((L0031Cq i).toQ : ℝ) := by
  intro i
  have h : (L0031Lo i).toQ ≤ (L0031Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0031Hhi : ∀ i, ((L0031Cq i).toQ : ℝ) ≤ ((L0031Hi i).toQ : ℝ) := by
  intro i
  have h : (L0031Cq i).toQ ≤ (L0031Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0031Hwlo : ∀ i, ((L0031Cq i).toQ : ℝ) - ((L0031Lo i).toQ : ℝ) ≤ ((L0031Wq i).toQ : ℝ) := by
  intro i
  have h : (L0031Cq i).toQ - (L0031Lo i).toQ ≤ (L0031Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0031Hwhi : ∀ i, ((L0031Hi i).toQ : ℝ) - ((L0031Cq i).toQ : ℝ) ≤ ((L0031Wq i).toQ : ℝ) := by
  intro i
  have h : (L0031Hi i).toQ - (L0031Cq i).toQ ≤ (L0031Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0031Ctx : NLCtx L0031Cert :=
  mkCtx L0031Cert L0031Hlo L0031Hhi L0031Hwlo L0031Hwhi

/-- **The packed terminal accepts `L0031`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0031Term : pCheckTerm L0031W L0031Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0031TermPos : ∀ x ∈ L0031Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0031Ctx) L0031W_le L0031W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0031Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0031Shape pshapes_len)
    L0031Shape hpos hfoldPS L0031Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0031Bank {x : Fin 6 → ℝ} (hx : x ∈ L0031Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0031TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
