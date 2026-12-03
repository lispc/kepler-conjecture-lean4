/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_130 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2080 -/

def L2080Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2080Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2080Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2080Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2080Cert : NLICert6 := mkRad2Cert L2080Lo L2080Hi L2080Cq L2080Wq

def L2080W : Fin 6 → PInt := rad2W L2080Cert

theorem L2080W_le : ∀ i, (L2080Cert.wq i).toQ ≤ (L2080W i).toQ := rad2W_le _

theorem L2080W_nonneg : ∀ i, 0 ≤ (L2080Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2080Wq i).toQ := by fin_cases i <;> norm_num [L2080Wq, QR.toQ]
  exact h

theorem L2080Shape : L2080Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2080Hlo : ∀ i, ((L2080Lo i).toQ : ℝ) ≤ ((L2080Cq i).toQ : ℝ) := by
  intro i
  have h : (L2080Lo i).toQ ≤ (L2080Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2080Hhi : ∀ i, ((L2080Cq i).toQ : ℝ) ≤ ((L2080Hi i).toQ : ℝ) := by
  intro i
  have h : (L2080Cq i).toQ ≤ (L2080Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2080Hwlo : ∀ i, ((L2080Cq i).toQ : ℝ) - ((L2080Lo i).toQ : ℝ) ≤ ((L2080Wq i).toQ : ℝ) := by
  intro i
  have h : (L2080Cq i).toQ - (L2080Lo i).toQ ≤ (L2080Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2080Hwhi : ∀ i, ((L2080Hi i).toQ : ℝ) - ((L2080Cq i).toQ : ℝ) ≤ ((L2080Wq i).toQ : ℝ) := by
  intro i
  have h : (L2080Hi i).toQ - (L2080Cq i).toQ ≤ (L2080Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2080Ctx : NLCtx L2080Cert :=
  mkCtx L2080Cert L2080Hlo L2080Hhi L2080Hwlo L2080Hwhi

/-- **The packed terminal accepts `L2080`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2080Term : pCheckTerm L2080W L2080Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2080TermPos : ∀ x ∈ L2080Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2080Ctx) L2080W_le L2080W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2080Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2080Shape pshapes_len)
    L2080Shape hpos hfoldPS L2080Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2080Bank {x : Fin 6 → ℝ} (hx : x ∈ L2080Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2080TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2081 -/

def L2081Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2081Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2081Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2081Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2081Cert : NLICert6 := mkRad2Cert L2081Lo L2081Hi L2081Cq L2081Wq

def L2081W : Fin 6 → PInt := rad2W L2081Cert

theorem L2081W_le : ∀ i, (L2081Cert.wq i).toQ ≤ (L2081W i).toQ := rad2W_le _

theorem L2081W_nonneg : ∀ i, 0 ≤ (L2081Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2081Wq i).toQ := by fin_cases i <;> norm_num [L2081Wq, QR.toQ]
  exact h

theorem L2081Shape : L2081Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2081Hlo : ∀ i, ((L2081Lo i).toQ : ℝ) ≤ ((L2081Cq i).toQ : ℝ) := by
  intro i
  have h : (L2081Lo i).toQ ≤ (L2081Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2081Hhi : ∀ i, ((L2081Cq i).toQ : ℝ) ≤ ((L2081Hi i).toQ : ℝ) := by
  intro i
  have h : (L2081Cq i).toQ ≤ (L2081Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2081Hwlo : ∀ i, ((L2081Cq i).toQ : ℝ) - ((L2081Lo i).toQ : ℝ) ≤ ((L2081Wq i).toQ : ℝ) := by
  intro i
  have h : (L2081Cq i).toQ - (L2081Lo i).toQ ≤ (L2081Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2081Hwhi : ∀ i, ((L2081Hi i).toQ : ℝ) - ((L2081Cq i).toQ : ℝ) ≤ ((L2081Wq i).toQ : ℝ) := by
  intro i
  have h : (L2081Hi i).toQ - (L2081Cq i).toQ ≤ (L2081Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2081Ctx : NLCtx L2081Cert :=
  mkCtx L2081Cert L2081Hlo L2081Hhi L2081Hwlo L2081Hwhi

/-- **The packed terminal accepts `L2081`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2081Term : pCheckTerm L2081W L2081Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2081TermPos : ∀ x ∈ L2081Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2081Ctx) L2081W_le L2081W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2081Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2081Shape pshapes_len)
    L2081Shape hpos hfoldPS L2081Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2081Bank {x : Fin 6 → ℝ} (hx : x ∈ L2081Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2081TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2082 -/

def L2082Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2082Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2082Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2082Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2082Cert : NLICert6 := mkRad2Cert L2082Lo L2082Hi L2082Cq L2082Wq

def L2082W : Fin 6 → PInt := rad2W L2082Cert

theorem L2082W_le : ∀ i, (L2082Cert.wq i).toQ ≤ (L2082W i).toQ := rad2W_le _

theorem L2082W_nonneg : ∀ i, 0 ≤ (L2082Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2082Wq i).toQ := by fin_cases i <;> norm_num [L2082Wq, QR.toQ]
  exact h

theorem L2082Shape : L2082Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2082Hlo : ∀ i, ((L2082Lo i).toQ : ℝ) ≤ ((L2082Cq i).toQ : ℝ) := by
  intro i
  have h : (L2082Lo i).toQ ≤ (L2082Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2082Hhi : ∀ i, ((L2082Cq i).toQ : ℝ) ≤ ((L2082Hi i).toQ : ℝ) := by
  intro i
  have h : (L2082Cq i).toQ ≤ (L2082Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2082Hwlo : ∀ i, ((L2082Cq i).toQ : ℝ) - ((L2082Lo i).toQ : ℝ) ≤ ((L2082Wq i).toQ : ℝ) := by
  intro i
  have h : (L2082Cq i).toQ - (L2082Lo i).toQ ≤ (L2082Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2082Hwhi : ∀ i, ((L2082Hi i).toQ : ℝ) - ((L2082Cq i).toQ : ℝ) ≤ ((L2082Wq i).toQ : ℝ) := by
  intro i
  have h : (L2082Hi i).toQ - (L2082Cq i).toQ ≤ (L2082Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2082Ctx : NLCtx L2082Cert :=
  mkCtx L2082Cert L2082Hlo L2082Hhi L2082Hwlo L2082Hwhi

/-- **The packed terminal accepts `L2082`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2082Term : pCheckTerm L2082W L2082Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2082TermPos : ∀ x ∈ L2082Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2082Ctx) L2082W_le L2082W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2082Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2082Shape pshapes_len)
    L2082Shape hpos hfoldPS L2082Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2082Bank {x : Fin 6 → ℝ} (hx : x ∈ L2082Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2082TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2083 -/

def L2083Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2083Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2083Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2083Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2083Cert : NLICert6 := mkRad2Cert L2083Lo L2083Hi L2083Cq L2083Wq

def L2083W : Fin 6 → PInt := rad2W L2083Cert

theorem L2083W_le : ∀ i, (L2083Cert.wq i).toQ ≤ (L2083W i).toQ := rad2W_le _

theorem L2083W_nonneg : ∀ i, 0 ≤ (L2083Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2083Wq i).toQ := by fin_cases i <;> norm_num [L2083Wq, QR.toQ]
  exact h

theorem L2083Shape : L2083Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2083Hlo : ∀ i, ((L2083Lo i).toQ : ℝ) ≤ ((L2083Cq i).toQ : ℝ) := by
  intro i
  have h : (L2083Lo i).toQ ≤ (L2083Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2083Hhi : ∀ i, ((L2083Cq i).toQ : ℝ) ≤ ((L2083Hi i).toQ : ℝ) := by
  intro i
  have h : (L2083Cq i).toQ ≤ (L2083Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2083Hwlo : ∀ i, ((L2083Cq i).toQ : ℝ) - ((L2083Lo i).toQ : ℝ) ≤ ((L2083Wq i).toQ : ℝ) := by
  intro i
  have h : (L2083Cq i).toQ - (L2083Lo i).toQ ≤ (L2083Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2083Hwhi : ∀ i, ((L2083Hi i).toQ : ℝ) - ((L2083Cq i).toQ : ℝ) ≤ ((L2083Wq i).toQ : ℝ) := by
  intro i
  have h : (L2083Hi i).toQ - (L2083Cq i).toQ ≤ (L2083Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2083Ctx : NLCtx L2083Cert :=
  mkCtx L2083Cert L2083Hlo L2083Hhi L2083Hwlo L2083Hwhi

/-- **The packed terminal accepts `L2083`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2083Term : pCheckTerm L2083W L2083Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2083TermPos : ∀ x ∈ L2083Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2083Ctx) L2083W_le L2083W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2083Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2083Shape pshapes_len)
    L2083Shape hpos hfoldPS L2083Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2083Bank {x : Fin 6 → ℝ} (hx : x ∈ L2083Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2083TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2084 -/

def L2084Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2084Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2084Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2084Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2084Cert : NLICert6 := mkRad2Cert L2084Lo L2084Hi L2084Cq L2084Wq

def L2084W : Fin 6 → PInt := rad2W L2084Cert

theorem L2084W_le : ∀ i, (L2084Cert.wq i).toQ ≤ (L2084W i).toQ := rad2W_le _

theorem L2084W_nonneg : ∀ i, 0 ≤ (L2084Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2084Wq i).toQ := by fin_cases i <;> norm_num [L2084Wq, QR.toQ]
  exact h

theorem L2084Shape : L2084Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2084Hlo : ∀ i, ((L2084Lo i).toQ : ℝ) ≤ ((L2084Cq i).toQ : ℝ) := by
  intro i
  have h : (L2084Lo i).toQ ≤ (L2084Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2084Hhi : ∀ i, ((L2084Cq i).toQ : ℝ) ≤ ((L2084Hi i).toQ : ℝ) := by
  intro i
  have h : (L2084Cq i).toQ ≤ (L2084Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2084Hwlo : ∀ i, ((L2084Cq i).toQ : ℝ) - ((L2084Lo i).toQ : ℝ) ≤ ((L2084Wq i).toQ : ℝ) := by
  intro i
  have h : (L2084Cq i).toQ - (L2084Lo i).toQ ≤ (L2084Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2084Hwhi : ∀ i, ((L2084Hi i).toQ : ℝ) - ((L2084Cq i).toQ : ℝ) ≤ ((L2084Wq i).toQ : ℝ) := by
  intro i
  have h : (L2084Hi i).toQ - (L2084Cq i).toQ ≤ (L2084Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2084Ctx : NLCtx L2084Cert :=
  mkCtx L2084Cert L2084Hlo L2084Hhi L2084Hwlo L2084Hwhi

/-- **The packed terminal accepts `L2084`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2084Term : pCheckTerm L2084W L2084Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2084TermPos : ∀ x ∈ L2084Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2084Ctx) L2084W_le L2084W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2084Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2084Shape pshapes_len)
    L2084Shape hpos hfoldPS L2084Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2084Bank {x : Fin 6 → ℝ} (hx : x ∈ L2084Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2084TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2085 -/

def L2085Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2085Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2085Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2085Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2085Cert : NLICert6 := mkRad2Cert L2085Lo L2085Hi L2085Cq L2085Wq

def L2085W : Fin 6 → PInt := rad2W L2085Cert

theorem L2085W_le : ∀ i, (L2085Cert.wq i).toQ ≤ (L2085W i).toQ := rad2W_le _

theorem L2085W_nonneg : ∀ i, 0 ≤ (L2085Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2085Wq i).toQ := by fin_cases i <;> norm_num [L2085Wq, QR.toQ]
  exact h

theorem L2085Shape : L2085Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2085Hlo : ∀ i, ((L2085Lo i).toQ : ℝ) ≤ ((L2085Cq i).toQ : ℝ) := by
  intro i
  have h : (L2085Lo i).toQ ≤ (L2085Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2085Hhi : ∀ i, ((L2085Cq i).toQ : ℝ) ≤ ((L2085Hi i).toQ : ℝ) := by
  intro i
  have h : (L2085Cq i).toQ ≤ (L2085Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2085Hwlo : ∀ i, ((L2085Cq i).toQ : ℝ) - ((L2085Lo i).toQ : ℝ) ≤ ((L2085Wq i).toQ : ℝ) := by
  intro i
  have h : (L2085Cq i).toQ - (L2085Lo i).toQ ≤ (L2085Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2085Hwhi : ∀ i, ((L2085Hi i).toQ : ℝ) - ((L2085Cq i).toQ : ℝ) ≤ ((L2085Wq i).toQ : ℝ) := by
  intro i
  have h : (L2085Hi i).toQ - (L2085Cq i).toQ ≤ (L2085Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2085Ctx : NLCtx L2085Cert :=
  mkCtx L2085Cert L2085Hlo L2085Hhi L2085Hwlo L2085Hwhi

/-- **The packed terminal accepts `L2085`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2085Term : pCheckTerm L2085W L2085Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2085TermPos : ∀ x ∈ L2085Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2085Ctx) L2085W_le L2085W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2085Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2085Shape pshapes_len)
    L2085Shape hpos hfoldPS L2085Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2085Bank {x : Fin 6 → ℝ} (hx : x ∈ L2085Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2085TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2086 -/

def L2086Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2086Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2086Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2086Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2086Cert : NLICert6 := mkRad2Cert L2086Lo L2086Hi L2086Cq L2086Wq

def L2086W : Fin 6 → PInt := rad2W L2086Cert

theorem L2086W_le : ∀ i, (L2086Cert.wq i).toQ ≤ (L2086W i).toQ := rad2W_le _

theorem L2086W_nonneg : ∀ i, 0 ≤ (L2086Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2086Wq i).toQ := by fin_cases i <;> norm_num [L2086Wq, QR.toQ]
  exact h

theorem L2086Shape : L2086Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2086Hlo : ∀ i, ((L2086Lo i).toQ : ℝ) ≤ ((L2086Cq i).toQ : ℝ) := by
  intro i
  have h : (L2086Lo i).toQ ≤ (L2086Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2086Hhi : ∀ i, ((L2086Cq i).toQ : ℝ) ≤ ((L2086Hi i).toQ : ℝ) := by
  intro i
  have h : (L2086Cq i).toQ ≤ (L2086Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2086Hwlo : ∀ i, ((L2086Cq i).toQ : ℝ) - ((L2086Lo i).toQ : ℝ) ≤ ((L2086Wq i).toQ : ℝ) := by
  intro i
  have h : (L2086Cq i).toQ - (L2086Lo i).toQ ≤ (L2086Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2086Hwhi : ∀ i, ((L2086Hi i).toQ : ℝ) - ((L2086Cq i).toQ : ℝ) ≤ ((L2086Wq i).toQ : ℝ) := by
  intro i
  have h : (L2086Hi i).toQ - (L2086Cq i).toQ ≤ (L2086Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2086Ctx : NLCtx L2086Cert :=
  mkCtx L2086Cert L2086Hlo L2086Hhi L2086Hwlo L2086Hwhi

/-- **The packed terminal accepts `L2086`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2086Term : pCheckTerm L2086W L2086Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2086TermPos : ∀ x ∈ L2086Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2086Ctx) L2086W_le L2086W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2086Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2086Shape pshapes_len)
    L2086Shape hpos hfoldPS L2086Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2086Bank {x : Fin 6 → ℝ} (hx : x ∈ L2086Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2086TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2087 -/

def L2087Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2087Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2087Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2087Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2087Cert : NLICert6 := mkRad2Cert L2087Lo L2087Hi L2087Cq L2087Wq

def L2087W : Fin 6 → PInt := rad2W L2087Cert

theorem L2087W_le : ∀ i, (L2087Cert.wq i).toQ ≤ (L2087W i).toQ := rad2W_le _

theorem L2087W_nonneg : ∀ i, 0 ≤ (L2087Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2087Wq i).toQ := by fin_cases i <;> norm_num [L2087Wq, QR.toQ]
  exact h

theorem L2087Shape : L2087Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2087Hlo : ∀ i, ((L2087Lo i).toQ : ℝ) ≤ ((L2087Cq i).toQ : ℝ) := by
  intro i
  have h : (L2087Lo i).toQ ≤ (L2087Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2087Hhi : ∀ i, ((L2087Cq i).toQ : ℝ) ≤ ((L2087Hi i).toQ : ℝ) := by
  intro i
  have h : (L2087Cq i).toQ ≤ (L2087Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2087Hwlo : ∀ i, ((L2087Cq i).toQ : ℝ) - ((L2087Lo i).toQ : ℝ) ≤ ((L2087Wq i).toQ : ℝ) := by
  intro i
  have h : (L2087Cq i).toQ - (L2087Lo i).toQ ≤ (L2087Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2087Hwhi : ∀ i, ((L2087Hi i).toQ : ℝ) - ((L2087Cq i).toQ : ℝ) ≤ ((L2087Wq i).toQ : ℝ) := by
  intro i
  have h : (L2087Hi i).toQ - (L2087Cq i).toQ ≤ (L2087Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2087Ctx : NLCtx L2087Cert :=
  mkCtx L2087Cert L2087Hlo L2087Hhi L2087Hwlo L2087Hwhi

/-- **The packed terminal accepts `L2087`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2087Term : pCheckTerm L2087W L2087Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2087TermPos : ∀ x ∈ L2087Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2087Ctx) L2087W_le L2087W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2087Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2087Shape pshapes_len)
    L2087Shape hpos hfoldPS L2087Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2087Bank {x : Fin 6 → ℝ} (hx : x ∈ L2087Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2087TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2088 -/

def L2088Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2088Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2088Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2088Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2088Cert : NLICert6 := mkRad2Cert L2088Lo L2088Hi L2088Cq L2088Wq

def L2088W : Fin 6 → PInt := rad2W L2088Cert

theorem L2088W_le : ∀ i, (L2088Cert.wq i).toQ ≤ (L2088W i).toQ := rad2W_le _

theorem L2088W_nonneg : ∀ i, 0 ≤ (L2088Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2088Wq i).toQ := by fin_cases i <;> norm_num [L2088Wq, QR.toQ]
  exact h

theorem L2088Shape : L2088Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2088Hlo : ∀ i, ((L2088Lo i).toQ : ℝ) ≤ ((L2088Cq i).toQ : ℝ) := by
  intro i
  have h : (L2088Lo i).toQ ≤ (L2088Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2088Hhi : ∀ i, ((L2088Cq i).toQ : ℝ) ≤ ((L2088Hi i).toQ : ℝ) := by
  intro i
  have h : (L2088Cq i).toQ ≤ (L2088Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2088Hwlo : ∀ i, ((L2088Cq i).toQ : ℝ) - ((L2088Lo i).toQ : ℝ) ≤ ((L2088Wq i).toQ : ℝ) := by
  intro i
  have h : (L2088Cq i).toQ - (L2088Lo i).toQ ≤ (L2088Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2088Hwhi : ∀ i, ((L2088Hi i).toQ : ℝ) - ((L2088Cq i).toQ : ℝ) ≤ ((L2088Wq i).toQ : ℝ) := by
  intro i
  have h : (L2088Hi i).toQ - (L2088Cq i).toQ ≤ (L2088Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2088Ctx : NLCtx L2088Cert :=
  mkCtx L2088Cert L2088Hlo L2088Hhi L2088Hwlo L2088Hwhi

/-- **The packed terminal accepts `L2088`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2088Term : pCheckTerm L2088W L2088Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2088TermPos : ∀ x ∈ L2088Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2088Ctx) L2088W_le L2088W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2088Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2088Shape pshapes_len)
    L2088Shape hpos hfoldPS L2088Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2088Bank {x : Fin 6 → ℝ} (hx : x ∈ L2088Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2088TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2089 -/

def L2089Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2089Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2089Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2089Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2089Cert : NLICert6 := mkRad2Cert L2089Lo L2089Hi L2089Cq L2089Wq

def L2089W : Fin 6 → PInt := rad2W L2089Cert

theorem L2089W_le : ∀ i, (L2089Cert.wq i).toQ ≤ (L2089W i).toQ := rad2W_le _

theorem L2089W_nonneg : ∀ i, 0 ≤ (L2089Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2089Wq i).toQ := by fin_cases i <;> norm_num [L2089Wq, QR.toQ]
  exact h

theorem L2089Shape : L2089Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2089Hlo : ∀ i, ((L2089Lo i).toQ : ℝ) ≤ ((L2089Cq i).toQ : ℝ) := by
  intro i
  have h : (L2089Lo i).toQ ≤ (L2089Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2089Hhi : ∀ i, ((L2089Cq i).toQ : ℝ) ≤ ((L2089Hi i).toQ : ℝ) := by
  intro i
  have h : (L2089Cq i).toQ ≤ (L2089Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2089Hwlo : ∀ i, ((L2089Cq i).toQ : ℝ) - ((L2089Lo i).toQ : ℝ) ≤ ((L2089Wq i).toQ : ℝ) := by
  intro i
  have h : (L2089Cq i).toQ - (L2089Lo i).toQ ≤ (L2089Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2089Hwhi : ∀ i, ((L2089Hi i).toQ : ℝ) - ((L2089Cq i).toQ : ℝ) ≤ ((L2089Wq i).toQ : ℝ) := by
  intro i
  have h : (L2089Hi i).toQ - (L2089Cq i).toQ ≤ (L2089Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2089Ctx : NLCtx L2089Cert :=
  mkCtx L2089Cert L2089Hlo L2089Hhi L2089Hwlo L2089Hwhi

/-- **The packed terminal accepts `L2089`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2089Term : pCheckTerm L2089W L2089Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2089TermPos : ∀ x ∈ L2089Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2089Ctx) L2089W_le L2089W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2089Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2089Shape pshapes_len)
    L2089Shape hpos hfoldPS L2089Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2089Bank {x : Fin 6 → ℝ} (hx : x ∈ L2089Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2089TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2090 -/

def L2090Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2090Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2090Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2090Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2090Cert : NLICert6 := mkRad2Cert L2090Lo L2090Hi L2090Cq L2090Wq

def L2090W : Fin 6 → PInt := rad2W L2090Cert

theorem L2090W_le : ∀ i, (L2090Cert.wq i).toQ ≤ (L2090W i).toQ := rad2W_le _

theorem L2090W_nonneg : ∀ i, 0 ≤ (L2090Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2090Wq i).toQ := by fin_cases i <;> norm_num [L2090Wq, QR.toQ]
  exact h

theorem L2090Shape : L2090Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2090Hlo : ∀ i, ((L2090Lo i).toQ : ℝ) ≤ ((L2090Cq i).toQ : ℝ) := by
  intro i
  have h : (L2090Lo i).toQ ≤ (L2090Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2090Hhi : ∀ i, ((L2090Cq i).toQ : ℝ) ≤ ((L2090Hi i).toQ : ℝ) := by
  intro i
  have h : (L2090Cq i).toQ ≤ (L2090Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2090Hwlo : ∀ i, ((L2090Cq i).toQ : ℝ) - ((L2090Lo i).toQ : ℝ) ≤ ((L2090Wq i).toQ : ℝ) := by
  intro i
  have h : (L2090Cq i).toQ - (L2090Lo i).toQ ≤ (L2090Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2090Hwhi : ∀ i, ((L2090Hi i).toQ : ℝ) - ((L2090Cq i).toQ : ℝ) ≤ ((L2090Wq i).toQ : ℝ) := by
  intro i
  have h : (L2090Hi i).toQ - (L2090Cq i).toQ ≤ (L2090Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2090Ctx : NLCtx L2090Cert :=
  mkCtx L2090Cert L2090Hlo L2090Hhi L2090Hwlo L2090Hwhi

/-- **The packed terminal accepts `L2090`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2090Term : pCheckTerm L2090W L2090Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2090TermPos : ∀ x ∈ L2090Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2090Ctx) L2090W_le L2090W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2090Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2090Shape pshapes_len)
    L2090Shape hpos hfoldPS L2090Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2090Bank {x : Fin 6 → ℝ} (hx : x ∈ L2090Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2090TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2091 -/

def L2091Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2091Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2091Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2091Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2091Cert : NLICert6 := mkRad2Cert L2091Lo L2091Hi L2091Cq L2091Wq

def L2091W : Fin 6 → PInt := rad2W L2091Cert

theorem L2091W_le : ∀ i, (L2091Cert.wq i).toQ ≤ (L2091W i).toQ := rad2W_le _

theorem L2091W_nonneg : ∀ i, 0 ≤ (L2091Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2091Wq i).toQ := by fin_cases i <;> norm_num [L2091Wq, QR.toQ]
  exact h

theorem L2091Shape : L2091Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2091Hlo : ∀ i, ((L2091Lo i).toQ : ℝ) ≤ ((L2091Cq i).toQ : ℝ) := by
  intro i
  have h : (L2091Lo i).toQ ≤ (L2091Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2091Hhi : ∀ i, ((L2091Cq i).toQ : ℝ) ≤ ((L2091Hi i).toQ : ℝ) := by
  intro i
  have h : (L2091Cq i).toQ ≤ (L2091Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2091Hwlo : ∀ i, ((L2091Cq i).toQ : ℝ) - ((L2091Lo i).toQ : ℝ) ≤ ((L2091Wq i).toQ : ℝ) := by
  intro i
  have h : (L2091Cq i).toQ - (L2091Lo i).toQ ≤ (L2091Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2091Hwhi : ∀ i, ((L2091Hi i).toQ : ℝ) - ((L2091Cq i).toQ : ℝ) ≤ ((L2091Wq i).toQ : ℝ) := by
  intro i
  have h : (L2091Hi i).toQ - (L2091Cq i).toQ ≤ (L2091Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2091Ctx : NLCtx L2091Cert :=
  mkCtx L2091Cert L2091Hlo L2091Hhi L2091Hwlo L2091Hwhi

/-- **The packed terminal accepts `L2091`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2091Term : pCheckTerm L2091W L2091Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2091TermPos : ∀ x ∈ L2091Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2091Ctx) L2091W_le L2091W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2091Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2091Shape pshapes_len)
    L2091Shape hpos hfoldPS L2091Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2091Bank {x : Fin 6 → ℝ} (hx : x ∈ L2091Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2091TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2092 -/

def L2092Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2092Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2092Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2092Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2092Cert : NLICert6 := mkRad2Cert L2092Lo L2092Hi L2092Cq L2092Wq

def L2092W : Fin 6 → PInt := rad2W L2092Cert

theorem L2092W_le : ∀ i, (L2092Cert.wq i).toQ ≤ (L2092W i).toQ := rad2W_le _

theorem L2092W_nonneg : ∀ i, 0 ≤ (L2092Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2092Wq i).toQ := by fin_cases i <;> norm_num [L2092Wq, QR.toQ]
  exact h

theorem L2092Shape : L2092Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2092Hlo : ∀ i, ((L2092Lo i).toQ : ℝ) ≤ ((L2092Cq i).toQ : ℝ) := by
  intro i
  have h : (L2092Lo i).toQ ≤ (L2092Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2092Hhi : ∀ i, ((L2092Cq i).toQ : ℝ) ≤ ((L2092Hi i).toQ : ℝ) := by
  intro i
  have h : (L2092Cq i).toQ ≤ (L2092Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2092Hwlo : ∀ i, ((L2092Cq i).toQ : ℝ) - ((L2092Lo i).toQ : ℝ) ≤ ((L2092Wq i).toQ : ℝ) := by
  intro i
  have h : (L2092Cq i).toQ - (L2092Lo i).toQ ≤ (L2092Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2092Hwhi : ∀ i, ((L2092Hi i).toQ : ℝ) - ((L2092Cq i).toQ : ℝ) ≤ ((L2092Wq i).toQ : ℝ) := by
  intro i
  have h : (L2092Hi i).toQ - (L2092Cq i).toQ ≤ (L2092Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2092Ctx : NLCtx L2092Cert :=
  mkCtx L2092Cert L2092Hlo L2092Hhi L2092Hwlo L2092Hwhi

/-- **The packed terminal accepts `L2092`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2092Term : pCheckTerm L2092W L2092Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2092TermPos : ∀ x ∈ L2092Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2092Ctx) L2092W_le L2092W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2092Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2092Shape pshapes_len)
    L2092Shape hpos hfoldPS L2092Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2092Bank {x : Fin 6 → ℝ} (hx : x ∈ L2092Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2092TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2093 -/

def L2093Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2093Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2093Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2093Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2093Cert : NLICert6 := mkRad2Cert L2093Lo L2093Hi L2093Cq L2093Wq

def L2093W : Fin 6 → PInt := rad2W L2093Cert

theorem L2093W_le : ∀ i, (L2093Cert.wq i).toQ ≤ (L2093W i).toQ := rad2W_le _

theorem L2093W_nonneg : ∀ i, 0 ≤ (L2093Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2093Wq i).toQ := by fin_cases i <;> norm_num [L2093Wq, QR.toQ]
  exact h

theorem L2093Shape : L2093Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2093Hlo : ∀ i, ((L2093Lo i).toQ : ℝ) ≤ ((L2093Cq i).toQ : ℝ) := by
  intro i
  have h : (L2093Lo i).toQ ≤ (L2093Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2093Hhi : ∀ i, ((L2093Cq i).toQ : ℝ) ≤ ((L2093Hi i).toQ : ℝ) := by
  intro i
  have h : (L2093Cq i).toQ ≤ (L2093Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2093Hwlo : ∀ i, ((L2093Cq i).toQ : ℝ) - ((L2093Lo i).toQ : ℝ) ≤ ((L2093Wq i).toQ : ℝ) := by
  intro i
  have h : (L2093Cq i).toQ - (L2093Lo i).toQ ≤ (L2093Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2093Hwhi : ∀ i, ((L2093Hi i).toQ : ℝ) - ((L2093Cq i).toQ : ℝ) ≤ ((L2093Wq i).toQ : ℝ) := by
  intro i
  have h : (L2093Hi i).toQ - (L2093Cq i).toQ ≤ (L2093Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2093Ctx : NLCtx L2093Cert :=
  mkCtx L2093Cert L2093Hlo L2093Hhi L2093Hwlo L2093Hwhi

/-- **The packed terminal accepts `L2093`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2093Term : pCheckTerm L2093W L2093Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2093TermPos : ∀ x ∈ L2093Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2093Ctx) L2093W_le L2093W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2093Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2093Shape pshapes_len)
    L2093Shape hpos hfoldPS L2093Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2093Bank {x : Fin 6 → ℝ} (hx : x ∈ L2093Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2093TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2094 -/

def L2094Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2094Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2094Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2094Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2094Cert : NLICert6 := mkRad2Cert L2094Lo L2094Hi L2094Cq L2094Wq

def L2094W : Fin 6 → PInt := rad2W L2094Cert

theorem L2094W_le : ∀ i, (L2094Cert.wq i).toQ ≤ (L2094W i).toQ := rad2W_le _

theorem L2094W_nonneg : ∀ i, 0 ≤ (L2094Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2094Wq i).toQ := by fin_cases i <;> norm_num [L2094Wq, QR.toQ]
  exact h

theorem L2094Shape : L2094Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2094Hlo : ∀ i, ((L2094Lo i).toQ : ℝ) ≤ ((L2094Cq i).toQ : ℝ) := by
  intro i
  have h : (L2094Lo i).toQ ≤ (L2094Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2094Hhi : ∀ i, ((L2094Cq i).toQ : ℝ) ≤ ((L2094Hi i).toQ : ℝ) := by
  intro i
  have h : (L2094Cq i).toQ ≤ (L2094Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2094Hwlo : ∀ i, ((L2094Cq i).toQ : ℝ) - ((L2094Lo i).toQ : ℝ) ≤ ((L2094Wq i).toQ : ℝ) := by
  intro i
  have h : (L2094Cq i).toQ - (L2094Lo i).toQ ≤ (L2094Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2094Hwhi : ∀ i, ((L2094Hi i).toQ : ℝ) - ((L2094Cq i).toQ : ℝ) ≤ ((L2094Wq i).toQ : ℝ) := by
  intro i
  have h : (L2094Hi i).toQ - (L2094Cq i).toQ ≤ (L2094Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2094Ctx : NLCtx L2094Cert :=
  mkCtx L2094Cert L2094Hlo L2094Hhi L2094Hwlo L2094Hwhi

/-- **The packed terminal accepts `L2094`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2094Term : pCheckTerm L2094W L2094Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2094TermPos : ∀ x ∈ L2094Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2094Ctx) L2094W_le L2094W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2094Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2094Shape pshapes_len)
    L2094Shape hpos hfoldPS L2094Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2094Bank {x : Fin 6 → ℝ} (hx : x ∈ L2094Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2094TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2095 -/

def L2095Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2095Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2095Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2095Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2095Cert : NLICert6 := mkRad2Cert L2095Lo L2095Hi L2095Cq L2095Wq

def L2095W : Fin 6 → PInt := rad2W L2095Cert

theorem L2095W_le : ∀ i, (L2095Cert.wq i).toQ ≤ (L2095W i).toQ := rad2W_le _

theorem L2095W_nonneg : ∀ i, 0 ≤ (L2095Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2095Wq i).toQ := by fin_cases i <;> norm_num [L2095Wq, QR.toQ]
  exact h

theorem L2095Shape : L2095Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2095Hlo : ∀ i, ((L2095Lo i).toQ : ℝ) ≤ ((L2095Cq i).toQ : ℝ) := by
  intro i
  have h : (L2095Lo i).toQ ≤ (L2095Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2095Hhi : ∀ i, ((L2095Cq i).toQ : ℝ) ≤ ((L2095Hi i).toQ : ℝ) := by
  intro i
  have h : (L2095Cq i).toQ ≤ (L2095Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2095Hwlo : ∀ i, ((L2095Cq i).toQ : ℝ) - ((L2095Lo i).toQ : ℝ) ≤ ((L2095Wq i).toQ : ℝ) := by
  intro i
  have h : (L2095Cq i).toQ - (L2095Lo i).toQ ≤ (L2095Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2095Hwhi : ∀ i, ((L2095Hi i).toQ : ℝ) - ((L2095Cq i).toQ : ℝ) ≤ ((L2095Wq i).toQ : ℝ) := by
  intro i
  have h : (L2095Hi i).toQ - (L2095Cq i).toQ ≤ (L2095Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2095Ctx : NLCtx L2095Cert :=
  mkCtx L2095Cert L2095Hlo L2095Hhi L2095Hwlo L2095Hwhi

/-- **The packed terminal accepts `L2095`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2095Term : pCheckTerm L2095W L2095Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2095TermPos : ∀ x ∈ L2095Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2095Ctx) L2095W_le L2095W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2095Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2095Shape pshapes_len)
    L2095Shape hpos hfoldPS L2095Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2095Bank {x : Fin 6 → ℝ} (hx : x ∈ L2095Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2095TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
