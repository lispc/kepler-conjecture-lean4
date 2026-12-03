/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_005 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0080 -/

def L0080Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0080Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0080Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0080Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0080Cert : NLICert6 := mkRad2Cert L0080Lo L0080Hi L0080Cq L0080Wq

def L0080W : Fin 6 → PInt := rad2W L0080Cert

theorem L0080W_le : ∀ i, (L0080Cert.wq i).toQ ≤ (L0080W i).toQ := rad2W_le _

theorem L0080W_nonneg : ∀ i, 0 ≤ (L0080Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0080Wq i).toQ := by fin_cases i <;> norm_num [L0080Wq, QR.toQ]
  exact h

theorem L0080Shape : L0080Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0080Hlo : ∀ i, ((L0080Lo i).toQ : ℝ) ≤ ((L0080Cq i).toQ : ℝ) := by
  intro i
  have h : (L0080Lo i).toQ ≤ (L0080Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0080Hhi : ∀ i, ((L0080Cq i).toQ : ℝ) ≤ ((L0080Hi i).toQ : ℝ) := by
  intro i
  have h : (L0080Cq i).toQ ≤ (L0080Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0080Hwlo : ∀ i, ((L0080Cq i).toQ : ℝ) - ((L0080Lo i).toQ : ℝ) ≤ ((L0080Wq i).toQ : ℝ) := by
  intro i
  have h : (L0080Cq i).toQ - (L0080Lo i).toQ ≤ (L0080Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0080Hwhi : ∀ i, ((L0080Hi i).toQ : ℝ) - ((L0080Cq i).toQ : ℝ) ≤ ((L0080Wq i).toQ : ℝ) := by
  intro i
  have h : (L0080Hi i).toQ - (L0080Cq i).toQ ≤ (L0080Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0080Ctx : NLCtx L0080Cert :=
  mkCtx L0080Cert L0080Hlo L0080Hhi L0080Hwlo L0080Hwhi

/-- **The packed terminal accepts `L0080`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0080Term : pCheckTerm L0080W L0080Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0080TermPos : ∀ x ∈ L0080Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0080Ctx) L0080W_le L0080W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0080Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0080Shape pshapes_len)
    L0080Shape hpos hfoldPS L0080Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0080Bank {x : Fin 6 → ℝ} (hx : x ∈ L0080Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0080TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0081 -/

def L0081Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0081Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0081Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0081Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0081Cert : NLICert6 := mkRad2Cert L0081Lo L0081Hi L0081Cq L0081Wq

def L0081W : Fin 6 → PInt := rad2W L0081Cert

theorem L0081W_le : ∀ i, (L0081Cert.wq i).toQ ≤ (L0081W i).toQ := rad2W_le _

theorem L0081W_nonneg : ∀ i, 0 ≤ (L0081Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0081Wq i).toQ := by fin_cases i <;> norm_num [L0081Wq, QR.toQ]
  exact h

theorem L0081Shape : L0081Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0081Hlo : ∀ i, ((L0081Lo i).toQ : ℝ) ≤ ((L0081Cq i).toQ : ℝ) := by
  intro i
  have h : (L0081Lo i).toQ ≤ (L0081Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0081Hhi : ∀ i, ((L0081Cq i).toQ : ℝ) ≤ ((L0081Hi i).toQ : ℝ) := by
  intro i
  have h : (L0081Cq i).toQ ≤ (L0081Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0081Hwlo : ∀ i, ((L0081Cq i).toQ : ℝ) - ((L0081Lo i).toQ : ℝ) ≤ ((L0081Wq i).toQ : ℝ) := by
  intro i
  have h : (L0081Cq i).toQ - (L0081Lo i).toQ ≤ (L0081Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0081Hwhi : ∀ i, ((L0081Hi i).toQ : ℝ) - ((L0081Cq i).toQ : ℝ) ≤ ((L0081Wq i).toQ : ℝ) := by
  intro i
  have h : (L0081Hi i).toQ - (L0081Cq i).toQ ≤ (L0081Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0081Ctx : NLCtx L0081Cert :=
  mkCtx L0081Cert L0081Hlo L0081Hhi L0081Hwlo L0081Hwhi

/-- **The packed terminal accepts `L0081`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0081Term : pCheckTerm L0081W L0081Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0081TermPos : ∀ x ∈ L0081Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0081Ctx) L0081W_le L0081W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0081Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0081Shape pshapes_len)
    L0081Shape hpos hfoldPS L0081Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0081Bank {x : Fin 6 → ℝ} (hx : x ∈ L0081Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0081TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0082 -/

def L0082Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0082Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0082Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0082Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0082Cert : NLICert6 := mkRad2Cert L0082Lo L0082Hi L0082Cq L0082Wq

def L0082W : Fin 6 → PInt := rad2W L0082Cert

theorem L0082W_le : ∀ i, (L0082Cert.wq i).toQ ≤ (L0082W i).toQ := rad2W_le _

theorem L0082W_nonneg : ∀ i, 0 ≤ (L0082Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0082Wq i).toQ := by fin_cases i <;> norm_num [L0082Wq, QR.toQ]
  exact h

theorem L0082Shape : L0082Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0082Hlo : ∀ i, ((L0082Lo i).toQ : ℝ) ≤ ((L0082Cq i).toQ : ℝ) := by
  intro i
  have h : (L0082Lo i).toQ ≤ (L0082Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0082Hhi : ∀ i, ((L0082Cq i).toQ : ℝ) ≤ ((L0082Hi i).toQ : ℝ) := by
  intro i
  have h : (L0082Cq i).toQ ≤ (L0082Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0082Hwlo : ∀ i, ((L0082Cq i).toQ : ℝ) - ((L0082Lo i).toQ : ℝ) ≤ ((L0082Wq i).toQ : ℝ) := by
  intro i
  have h : (L0082Cq i).toQ - (L0082Lo i).toQ ≤ (L0082Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0082Hwhi : ∀ i, ((L0082Hi i).toQ : ℝ) - ((L0082Cq i).toQ : ℝ) ≤ ((L0082Wq i).toQ : ℝ) := by
  intro i
  have h : (L0082Hi i).toQ - (L0082Cq i).toQ ≤ (L0082Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0082Ctx : NLCtx L0082Cert :=
  mkCtx L0082Cert L0082Hlo L0082Hhi L0082Hwlo L0082Hwhi

/-- **The packed terminal accepts `L0082`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0082Term : pCheckTerm L0082W L0082Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0082TermPos : ∀ x ∈ L0082Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0082Ctx) L0082W_le L0082W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0082Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0082Shape pshapes_len)
    L0082Shape hpos hfoldPS L0082Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0082Bank {x : Fin 6 → ℝ} (hx : x ∈ L0082Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0082TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0083 -/

def L0083Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0083Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0083Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0083Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0083Cert : NLICert6 := mkRad2Cert L0083Lo L0083Hi L0083Cq L0083Wq

def L0083W : Fin 6 → PInt := rad2W L0083Cert

theorem L0083W_le : ∀ i, (L0083Cert.wq i).toQ ≤ (L0083W i).toQ := rad2W_le _

theorem L0083W_nonneg : ∀ i, 0 ≤ (L0083Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0083Wq i).toQ := by fin_cases i <;> norm_num [L0083Wq, QR.toQ]
  exact h

theorem L0083Shape : L0083Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0083Hlo : ∀ i, ((L0083Lo i).toQ : ℝ) ≤ ((L0083Cq i).toQ : ℝ) := by
  intro i
  have h : (L0083Lo i).toQ ≤ (L0083Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0083Hhi : ∀ i, ((L0083Cq i).toQ : ℝ) ≤ ((L0083Hi i).toQ : ℝ) := by
  intro i
  have h : (L0083Cq i).toQ ≤ (L0083Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0083Hwlo : ∀ i, ((L0083Cq i).toQ : ℝ) - ((L0083Lo i).toQ : ℝ) ≤ ((L0083Wq i).toQ : ℝ) := by
  intro i
  have h : (L0083Cq i).toQ - (L0083Lo i).toQ ≤ (L0083Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0083Hwhi : ∀ i, ((L0083Hi i).toQ : ℝ) - ((L0083Cq i).toQ : ℝ) ≤ ((L0083Wq i).toQ : ℝ) := by
  intro i
  have h : (L0083Hi i).toQ - (L0083Cq i).toQ ≤ (L0083Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0083Ctx : NLCtx L0083Cert :=
  mkCtx L0083Cert L0083Hlo L0083Hhi L0083Hwlo L0083Hwhi

/-- **The packed terminal accepts `L0083`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0083Term : pCheckTerm L0083W L0083Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0083TermPos : ∀ x ∈ L0083Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0083Ctx) L0083W_le L0083W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0083Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0083Shape pshapes_len)
    L0083Shape hpos hfoldPS L0083Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0083Bank {x : Fin 6 → ℝ} (hx : x ∈ L0083Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0083TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0084 -/

def L0084Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0084Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0084Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0084Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0084Cert : NLICert6 := mkRad2Cert L0084Lo L0084Hi L0084Cq L0084Wq

def L0084W : Fin 6 → PInt := rad2W L0084Cert

theorem L0084W_le : ∀ i, (L0084Cert.wq i).toQ ≤ (L0084W i).toQ := rad2W_le _

theorem L0084W_nonneg : ∀ i, 0 ≤ (L0084Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0084Wq i).toQ := by fin_cases i <;> norm_num [L0084Wq, QR.toQ]
  exact h

theorem L0084Shape : L0084Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0084Hlo : ∀ i, ((L0084Lo i).toQ : ℝ) ≤ ((L0084Cq i).toQ : ℝ) := by
  intro i
  have h : (L0084Lo i).toQ ≤ (L0084Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0084Hhi : ∀ i, ((L0084Cq i).toQ : ℝ) ≤ ((L0084Hi i).toQ : ℝ) := by
  intro i
  have h : (L0084Cq i).toQ ≤ (L0084Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0084Hwlo : ∀ i, ((L0084Cq i).toQ : ℝ) - ((L0084Lo i).toQ : ℝ) ≤ ((L0084Wq i).toQ : ℝ) := by
  intro i
  have h : (L0084Cq i).toQ - (L0084Lo i).toQ ≤ (L0084Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0084Hwhi : ∀ i, ((L0084Hi i).toQ : ℝ) - ((L0084Cq i).toQ : ℝ) ≤ ((L0084Wq i).toQ : ℝ) := by
  intro i
  have h : (L0084Hi i).toQ - (L0084Cq i).toQ ≤ (L0084Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0084Ctx : NLCtx L0084Cert :=
  mkCtx L0084Cert L0084Hlo L0084Hhi L0084Hwlo L0084Hwhi

/-- **The packed terminal accepts `L0084`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0084Term : pCheckTerm L0084W L0084Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0084TermPos : ∀ x ∈ L0084Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0084Ctx) L0084W_le L0084W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0084Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0084Shape pshapes_len)
    L0084Shape hpos hfoldPS L0084Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0084Bank {x : Fin 6 → ℝ} (hx : x ∈ L0084Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0084TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0085 -/

def L0085Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0085Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0085Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0085Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0085Cert : NLICert6 := mkRad2Cert L0085Lo L0085Hi L0085Cq L0085Wq

def L0085W : Fin 6 → PInt := rad2W L0085Cert

theorem L0085W_le : ∀ i, (L0085Cert.wq i).toQ ≤ (L0085W i).toQ := rad2W_le _

theorem L0085W_nonneg : ∀ i, 0 ≤ (L0085Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0085Wq i).toQ := by fin_cases i <;> norm_num [L0085Wq, QR.toQ]
  exact h

theorem L0085Shape : L0085Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0085Hlo : ∀ i, ((L0085Lo i).toQ : ℝ) ≤ ((L0085Cq i).toQ : ℝ) := by
  intro i
  have h : (L0085Lo i).toQ ≤ (L0085Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0085Hhi : ∀ i, ((L0085Cq i).toQ : ℝ) ≤ ((L0085Hi i).toQ : ℝ) := by
  intro i
  have h : (L0085Cq i).toQ ≤ (L0085Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0085Hwlo : ∀ i, ((L0085Cq i).toQ : ℝ) - ((L0085Lo i).toQ : ℝ) ≤ ((L0085Wq i).toQ : ℝ) := by
  intro i
  have h : (L0085Cq i).toQ - (L0085Lo i).toQ ≤ (L0085Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0085Hwhi : ∀ i, ((L0085Hi i).toQ : ℝ) - ((L0085Cq i).toQ : ℝ) ≤ ((L0085Wq i).toQ : ℝ) := by
  intro i
  have h : (L0085Hi i).toQ - (L0085Cq i).toQ ≤ (L0085Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0085Ctx : NLCtx L0085Cert :=
  mkCtx L0085Cert L0085Hlo L0085Hhi L0085Hwlo L0085Hwhi

/-- **The packed terminal accepts `L0085`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0085Term : pCheckTerm L0085W L0085Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0085TermPos : ∀ x ∈ L0085Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0085Ctx) L0085W_le L0085W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0085Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0085Shape pshapes_len)
    L0085Shape hpos hfoldPS L0085Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0085Bank {x : Fin 6 → ℝ} (hx : x ∈ L0085Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0085TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0086 -/

def L0086Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0086Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0086Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0086Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0086Cert : NLICert6 := mkRad2Cert L0086Lo L0086Hi L0086Cq L0086Wq

def L0086W : Fin 6 → PInt := rad2W L0086Cert

theorem L0086W_le : ∀ i, (L0086Cert.wq i).toQ ≤ (L0086W i).toQ := rad2W_le _

theorem L0086W_nonneg : ∀ i, 0 ≤ (L0086Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0086Wq i).toQ := by fin_cases i <;> norm_num [L0086Wq, QR.toQ]
  exact h

theorem L0086Shape : L0086Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0086Hlo : ∀ i, ((L0086Lo i).toQ : ℝ) ≤ ((L0086Cq i).toQ : ℝ) := by
  intro i
  have h : (L0086Lo i).toQ ≤ (L0086Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0086Hhi : ∀ i, ((L0086Cq i).toQ : ℝ) ≤ ((L0086Hi i).toQ : ℝ) := by
  intro i
  have h : (L0086Cq i).toQ ≤ (L0086Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0086Hwlo : ∀ i, ((L0086Cq i).toQ : ℝ) - ((L0086Lo i).toQ : ℝ) ≤ ((L0086Wq i).toQ : ℝ) := by
  intro i
  have h : (L0086Cq i).toQ - (L0086Lo i).toQ ≤ (L0086Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0086Hwhi : ∀ i, ((L0086Hi i).toQ : ℝ) - ((L0086Cq i).toQ : ℝ) ≤ ((L0086Wq i).toQ : ℝ) := by
  intro i
  have h : (L0086Hi i).toQ - (L0086Cq i).toQ ≤ (L0086Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0086Ctx : NLCtx L0086Cert :=
  mkCtx L0086Cert L0086Hlo L0086Hhi L0086Hwlo L0086Hwhi

/-- **The packed terminal accepts `L0086`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0086Term : pCheckTerm L0086W L0086Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0086TermPos : ∀ x ∈ L0086Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0086Ctx) L0086W_le L0086W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0086Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0086Shape pshapes_len)
    L0086Shape hpos hfoldPS L0086Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0086Bank {x : Fin 6 → ℝ} (hx : x ∈ L0086Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0086TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0087 -/

def L0087Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0087Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0087Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0087Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0087Cert : NLICert6 := mkRad2Cert L0087Lo L0087Hi L0087Cq L0087Wq

def L0087W : Fin 6 → PInt := rad2W L0087Cert

theorem L0087W_le : ∀ i, (L0087Cert.wq i).toQ ≤ (L0087W i).toQ := rad2W_le _

theorem L0087W_nonneg : ∀ i, 0 ≤ (L0087Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0087Wq i).toQ := by fin_cases i <;> norm_num [L0087Wq, QR.toQ]
  exact h

theorem L0087Shape : L0087Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0087Hlo : ∀ i, ((L0087Lo i).toQ : ℝ) ≤ ((L0087Cq i).toQ : ℝ) := by
  intro i
  have h : (L0087Lo i).toQ ≤ (L0087Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0087Hhi : ∀ i, ((L0087Cq i).toQ : ℝ) ≤ ((L0087Hi i).toQ : ℝ) := by
  intro i
  have h : (L0087Cq i).toQ ≤ (L0087Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0087Hwlo : ∀ i, ((L0087Cq i).toQ : ℝ) - ((L0087Lo i).toQ : ℝ) ≤ ((L0087Wq i).toQ : ℝ) := by
  intro i
  have h : (L0087Cq i).toQ - (L0087Lo i).toQ ≤ (L0087Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0087Hwhi : ∀ i, ((L0087Hi i).toQ : ℝ) - ((L0087Cq i).toQ : ℝ) ≤ ((L0087Wq i).toQ : ℝ) := by
  intro i
  have h : (L0087Hi i).toQ - (L0087Cq i).toQ ≤ (L0087Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0087Ctx : NLCtx L0087Cert :=
  mkCtx L0087Cert L0087Hlo L0087Hhi L0087Hwlo L0087Hwhi

/-- **The packed terminal accepts `L0087`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0087Term : pCheckTerm L0087W L0087Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0087TermPos : ∀ x ∈ L0087Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0087Ctx) L0087W_le L0087W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0087Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0087Shape pshapes_len)
    L0087Shape hpos hfoldPS L0087Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0087Bank {x : Fin 6 → ℝ} (hx : x ∈ L0087Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0087TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0088 -/

def L0088Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0088Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0088Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0088Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0088Cert : NLICert6 := mkRad2Cert L0088Lo L0088Hi L0088Cq L0088Wq

def L0088W : Fin 6 → PInt := rad2W L0088Cert

theorem L0088W_le : ∀ i, (L0088Cert.wq i).toQ ≤ (L0088W i).toQ := rad2W_le _

theorem L0088W_nonneg : ∀ i, 0 ≤ (L0088Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0088Wq i).toQ := by fin_cases i <;> norm_num [L0088Wq, QR.toQ]
  exact h

theorem L0088Shape : L0088Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0088Hlo : ∀ i, ((L0088Lo i).toQ : ℝ) ≤ ((L0088Cq i).toQ : ℝ) := by
  intro i
  have h : (L0088Lo i).toQ ≤ (L0088Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0088Hhi : ∀ i, ((L0088Cq i).toQ : ℝ) ≤ ((L0088Hi i).toQ : ℝ) := by
  intro i
  have h : (L0088Cq i).toQ ≤ (L0088Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0088Hwlo : ∀ i, ((L0088Cq i).toQ : ℝ) - ((L0088Lo i).toQ : ℝ) ≤ ((L0088Wq i).toQ : ℝ) := by
  intro i
  have h : (L0088Cq i).toQ - (L0088Lo i).toQ ≤ (L0088Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0088Hwhi : ∀ i, ((L0088Hi i).toQ : ℝ) - ((L0088Cq i).toQ : ℝ) ≤ ((L0088Wq i).toQ : ℝ) := by
  intro i
  have h : (L0088Hi i).toQ - (L0088Cq i).toQ ≤ (L0088Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0088Ctx : NLCtx L0088Cert :=
  mkCtx L0088Cert L0088Hlo L0088Hhi L0088Hwlo L0088Hwhi

/-- **The packed terminal accepts `L0088`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0088Term : pCheckTerm L0088W L0088Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0088TermPos : ∀ x ∈ L0088Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0088Ctx) L0088W_le L0088W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0088Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0088Shape pshapes_len)
    L0088Shape hpos hfoldPS L0088Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0088Bank {x : Fin 6 → ℝ} (hx : x ∈ L0088Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0088TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0089 -/

def L0089Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0089Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0089Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0089Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0089Cert : NLICert6 := mkRad2Cert L0089Lo L0089Hi L0089Cq L0089Wq

def L0089W : Fin 6 → PInt := rad2W L0089Cert

theorem L0089W_le : ∀ i, (L0089Cert.wq i).toQ ≤ (L0089W i).toQ := rad2W_le _

theorem L0089W_nonneg : ∀ i, 0 ≤ (L0089Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0089Wq i).toQ := by fin_cases i <;> norm_num [L0089Wq, QR.toQ]
  exact h

theorem L0089Shape : L0089Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0089Hlo : ∀ i, ((L0089Lo i).toQ : ℝ) ≤ ((L0089Cq i).toQ : ℝ) := by
  intro i
  have h : (L0089Lo i).toQ ≤ (L0089Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0089Hhi : ∀ i, ((L0089Cq i).toQ : ℝ) ≤ ((L0089Hi i).toQ : ℝ) := by
  intro i
  have h : (L0089Cq i).toQ ≤ (L0089Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0089Hwlo : ∀ i, ((L0089Cq i).toQ : ℝ) - ((L0089Lo i).toQ : ℝ) ≤ ((L0089Wq i).toQ : ℝ) := by
  intro i
  have h : (L0089Cq i).toQ - (L0089Lo i).toQ ≤ (L0089Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0089Hwhi : ∀ i, ((L0089Hi i).toQ : ℝ) - ((L0089Cq i).toQ : ℝ) ≤ ((L0089Wq i).toQ : ℝ) := by
  intro i
  have h : (L0089Hi i).toQ - (L0089Cq i).toQ ≤ (L0089Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0089Ctx : NLCtx L0089Cert :=
  mkCtx L0089Cert L0089Hlo L0089Hhi L0089Hwlo L0089Hwhi

/-- **The packed terminal accepts `L0089`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0089Term : pCheckTerm L0089W L0089Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0089TermPos : ∀ x ∈ L0089Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0089Ctx) L0089W_le L0089W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0089Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0089Shape pshapes_len)
    L0089Shape hpos hfoldPS L0089Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0089Bank {x : Fin 6 → ℝ} (hx : x ∈ L0089Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0089TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0090 -/

def L0090Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0090Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0090Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0090Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0090Cert : NLICert6 := mkRad2Cert L0090Lo L0090Hi L0090Cq L0090Wq

def L0090W : Fin 6 → PInt := rad2W L0090Cert

theorem L0090W_le : ∀ i, (L0090Cert.wq i).toQ ≤ (L0090W i).toQ := rad2W_le _

theorem L0090W_nonneg : ∀ i, 0 ≤ (L0090Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0090Wq i).toQ := by fin_cases i <;> norm_num [L0090Wq, QR.toQ]
  exact h

theorem L0090Shape : L0090Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0090Hlo : ∀ i, ((L0090Lo i).toQ : ℝ) ≤ ((L0090Cq i).toQ : ℝ) := by
  intro i
  have h : (L0090Lo i).toQ ≤ (L0090Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0090Hhi : ∀ i, ((L0090Cq i).toQ : ℝ) ≤ ((L0090Hi i).toQ : ℝ) := by
  intro i
  have h : (L0090Cq i).toQ ≤ (L0090Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0090Hwlo : ∀ i, ((L0090Cq i).toQ : ℝ) - ((L0090Lo i).toQ : ℝ) ≤ ((L0090Wq i).toQ : ℝ) := by
  intro i
  have h : (L0090Cq i).toQ - (L0090Lo i).toQ ≤ (L0090Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0090Hwhi : ∀ i, ((L0090Hi i).toQ : ℝ) - ((L0090Cq i).toQ : ℝ) ≤ ((L0090Wq i).toQ : ℝ) := by
  intro i
  have h : (L0090Hi i).toQ - (L0090Cq i).toQ ≤ (L0090Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0090Ctx : NLCtx L0090Cert :=
  mkCtx L0090Cert L0090Hlo L0090Hhi L0090Hwlo L0090Hwhi

/-- **The packed terminal accepts `L0090`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0090Term : pCheckTerm L0090W L0090Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0090TermPos : ∀ x ∈ L0090Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0090Ctx) L0090W_le L0090W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0090Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0090Shape pshapes_len)
    L0090Shape hpos hfoldPS L0090Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0090Bank {x : Fin 6 → ℝ} (hx : x ∈ L0090Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0090TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0091 -/

def L0091Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0091Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0091Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0091Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0091Cert : NLICert6 := mkRad2Cert L0091Lo L0091Hi L0091Cq L0091Wq

def L0091W : Fin 6 → PInt := rad2W L0091Cert

theorem L0091W_le : ∀ i, (L0091Cert.wq i).toQ ≤ (L0091W i).toQ := rad2W_le _

theorem L0091W_nonneg : ∀ i, 0 ≤ (L0091Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0091Wq i).toQ := by fin_cases i <;> norm_num [L0091Wq, QR.toQ]
  exact h

theorem L0091Shape : L0091Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0091Hlo : ∀ i, ((L0091Lo i).toQ : ℝ) ≤ ((L0091Cq i).toQ : ℝ) := by
  intro i
  have h : (L0091Lo i).toQ ≤ (L0091Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0091Hhi : ∀ i, ((L0091Cq i).toQ : ℝ) ≤ ((L0091Hi i).toQ : ℝ) := by
  intro i
  have h : (L0091Cq i).toQ ≤ (L0091Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0091Hwlo : ∀ i, ((L0091Cq i).toQ : ℝ) - ((L0091Lo i).toQ : ℝ) ≤ ((L0091Wq i).toQ : ℝ) := by
  intro i
  have h : (L0091Cq i).toQ - (L0091Lo i).toQ ≤ (L0091Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0091Hwhi : ∀ i, ((L0091Hi i).toQ : ℝ) - ((L0091Cq i).toQ : ℝ) ≤ ((L0091Wq i).toQ : ℝ) := by
  intro i
  have h : (L0091Hi i).toQ - (L0091Cq i).toQ ≤ (L0091Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0091Ctx : NLCtx L0091Cert :=
  mkCtx L0091Cert L0091Hlo L0091Hhi L0091Hwlo L0091Hwhi

/-- **The packed terminal accepts `L0091`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0091Term : pCheckTerm L0091W L0091Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0091TermPos : ∀ x ∈ L0091Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0091Ctx) L0091W_le L0091W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0091Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0091Shape pshapes_len)
    L0091Shape hpos hfoldPS L0091Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0091Bank {x : Fin 6 → ℝ} (hx : x ∈ L0091Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0091TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0092 -/

def L0092Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0092Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0092Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0092Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0092Cert : NLICert6 := mkRad2Cert L0092Lo L0092Hi L0092Cq L0092Wq

def L0092W : Fin 6 → PInt := rad2W L0092Cert

theorem L0092W_le : ∀ i, (L0092Cert.wq i).toQ ≤ (L0092W i).toQ := rad2W_le _

theorem L0092W_nonneg : ∀ i, 0 ≤ (L0092Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0092Wq i).toQ := by fin_cases i <;> norm_num [L0092Wq, QR.toQ]
  exact h

theorem L0092Shape : L0092Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0092Hlo : ∀ i, ((L0092Lo i).toQ : ℝ) ≤ ((L0092Cq i).toQ : ℝ) := by
  intro i
  have h : (L0092Lo i).toQ ≤ (L0092Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0092Hhi : ∀ i, ((L0092Cq i).toQ : ℝ) ≤ ((L0092Hi i).toQ : ℝ) := by
  intro i
  have h : (L0092Cq i).toQ ≤ (L0092Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0092Hwlo : ∀ i, ((L0092Cq i).toQ : ℝ) - ((L0092Lo i).toQ : ℝ) ≤ ((L0092Wq i).toQ : ℝ) := by
  intro i
  have h : (L0092Cq i).toQ - (L0092Lo i).toQ ≤ (L0092Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0092Hwhi : ∀ i, ((L0092Hi i).toQ : ℝ) - ((L0092Cq i).toQ : ℝ) ≤ ((L0092Wq i).toQ : ℝ) := by
  intro i
  have h : (L0092Hi i).toQ - (L0092Cq i).toQ ≤ (L0092Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0092Ctx : NLCtx L0092Cert :=
  mkCtx L0092Cert L0092Hlo L0092Hhi L0092Hwlo L0092Hwhi

/-- **The packed terminal accepts `L0092`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0092Term : pCheckTerm L0092W L0092Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0092TermPos : ∀ x ∈ L0092Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0092Ctx) L0092W_le L0092W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0092Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0092Shape pshapes_len)
    L0092Shape hpos hfoldPS L0092Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0092Bank {x : Fin 6 → ℝ} (hx : x ∈ L0092Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0092TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0093 -/

def L0093Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0093Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0093Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0093Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0093Cert : NLICert6 := mkRad2Cert L0093Lo L0093Hi L0093Cq L0093Wq

def L0093W : Fin 6 → PInt := rad2W L0093Cert

theorem L0093W_le : ∀ i, (L0093Cert.wq i).toQ ≤ (L0093W i).toQ := rad2W_le _

theorem L0093W_nonneg : ∀ i, 0 ≤ (L0093Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0093Wq i).toQ := by fin_cases i <;> norm_num [L0093Wq, QR.toQ]
  exact h

theorem L0093Shape : L0093Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0093Hlo : ∀ i, ((L0093Lo i).toQ : ℝ) ≤ ((L0093Cq i).toQ : ℝ) := by
  intro i
  have h : (L0093Lo i).toQ ≤ (L0093Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0093Hhi : ∀ i, ((L0093Cq i).toQ : ℝ) ≤ ((L0093Hi i).toQ : ℝ) := by
  intro i
  have h : (L0093Cq i).toQ ≤ (L0093Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0093Hwlo : ∀ i, ((L0093Cq i).toQ : ℝ) - ((L0093Lo i).toQ : ℝ) ≤ ((L0093Wq i).toQ : ℝ) := by
  intro i
  have h : (L0093Cq i).toQ - (L0093Lo i).toQ ≤ (L0093Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0093Hwhi : ∀ i, ((L0093Hi i).toQ : ℝ) - ((L0093Cq i).toQ : ℝ) ≤ ((L0093Wq i).toQ : ℝ) := by
  intro i
  have h : (L0093Hi i).toQ - (L0093Cq i).toQ ≤ (L0093Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0093Ctx : NLCtx L0093Cert :=
  mkCtx L0093Cert L0093Hlo L0093Hhi L0093Hwlo L0093Hwhi

/-- **The packed terminal accepts `L0093`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0093Term : pCheckTerm L0093W L0093Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0093TermPos : ∀ x ∈ L0093Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0093Ctx) L0093W_le L0093W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0093Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0093Shape pshapes_len)
    L0093Shape hpos hfoldPS L0093Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0093Bank {x : Fin 6 → ℝ} (hx : x ∈ L0093Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0093TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0094 -/

def L0094Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0094Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0094Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0094Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0094Cert : NLICert6 := mkRad2Cert L0094Lo L0094Hi L0094Cq L0094Wq

def L0094W : Fin 6 → PInt := rad2W L0094Cert

theorem L0094W_le : ∀ i, (L0094Cert.wq i).toQ ≤ (L0094W i).toQ := rad2W_le _

theorem L0094W_nonneg : ∀ i, 0 ≤ (L0094Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0094Wq i).toQ := by fin_cases i <;> norm_num [L0094Wq, QR.toQ]
  exact h

theorem L0094Shape : L0094Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0094Hlo : ∀ i, ((L0094Lo i).toQ : ℝ) ≤ ((L0094Cq i).toQ : ℝ) := by
  intro i
  have h : (L0094Lo i).toQ ≤ (L0094Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0094Hhi : ∀ i, ((L0094Cq i).toQ : ℝ) ≤ ((L0094Hi i).toQ : ℝ) := by
  intro i
  have h : (L0094Cq i).toQ ≤ (L0094Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0094Hwlo : ∀ i, ((L0094Cq i).toQ : ℝ) - ((L0094Lo i).toQ : ℝ) ≤ ((L0094Wq i).toQ : ℝ) := by
  intro i
  have h : (L0094Cq i).toQ - (L0094Lo i).toQ ≤ (L0094Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0094Hwhi : ∀ i, ((L0094Hi i).toQ : ℝ) - ((L0094Cq i).toQ : ℝ) ≤ ((L0094Wq i).toQ : ℝ) := by
  intro i
  have h : (L0094Hi i).toQ - (L0094Cq i).toQ ≤ (L0094Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0094Ctx : NLCtx L0094Cert :=
  mkCtx L0094Cert L0094Hlo L0094Hhi L0094Hwlo L0094Hwhi

/-- **The packed terminal accepts `L0094`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0094Term : pCheckTerm L0094W L0094Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0094TermPos : ∀ x ∈ L0094Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0094Ctx) L0094W_le L0094W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0094Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0094Shape pshapes_len)
    L0094Shape hpos hfoldPS L0094Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0094Bank {x : Fin 6 → ℝ} (hx : x ∈ L0094Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0094TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0095 -/

def L0095Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0095Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0095Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0095Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0095Cert : NLICert6 := mkRad2Cert L0095Lo L0095Hi L0095Cq L0095Wq

def L0095W : Fin 6 → PInt := rad2W L0095Cert

theorem L0095W_le : ∀ i, (L0095Cert.wq i).toQ ≤ (L0095W i).toQ := rad2W_le _

theorem L0095W_nonneg : ∀ i, 0 ≤ (L0095Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0095Wq i).toQ := by fin_cases i <;> norm_num [L0095Wq, QR.toQ]
  exact h

theorem L0095Shape : L0095Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0095Hlo : ∀ i, ((L0095Lo i).toQ : ℝ) ≤ ((L0095Cq i).toQ : ℝ) := by
  intro i
  have h : (L0095Lo i).toQ ≤ (L0095Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0095Hhi : ∀ i, ((L0095Cq i).toQ : ℝ) ≤ ((L0095Hi i).toQ : ℝ) := by
  intro i
  have h : (L0095Cq i).toQ ≤ (L0095Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0095Hwlo : ∀ i, ((L0095Cq i).toQ : ℝ) - ((L0095Lo i).toQ : ℝ) ≤ ((L0095Wq i).toQ : ℝ) := by
  intro i
  have h : (L0095Cq i).toQ - (L0095Lo i).toQ ≤ (L0095Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0095Hwhi : ∀ i, ((L0095Hi i).toQ : ℝ) - ((L0095Cq i).toQ : ℝ) ≤ ((L0095Wq i).toQ : ℝ) := by
  intro i
  have h : (L0095Hi i).toQ - (L0095Cq i).toQ ≤ (L0095Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0095Ctx : NLCtx L0095Cert :=
  mkCtx L0095Cert L0095Hlo L0095Hhi L0095Hwlo L0095Hwhi

/-- **The packed terminal accepts `L0095`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0095Term : pCheckTerm L0095W L0095Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0095TermPos : ∀ x ∈ L0095Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0095Ctx) L0095W_le L0095W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0095Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0095Shape pshapes_len)
    L0095Shape hpos hfoldPS L0095Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0095Bank {x : Fin 6 → ℝ} (hx : x ∈ L0095Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0095TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
