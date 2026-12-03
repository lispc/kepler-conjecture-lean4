/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_230 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3680 -/

def L3680Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3680Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(15397 : Int), 6249⟩]
def L3680Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L3680Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L3680Cert : NLICert6 := mkRad2Cert L3680Lo L3680Hi L3680Cq L3680Wq

def L3680W : Fin 6 → PInt := rad2W L3680Cert

theorem L3680W_le : ∀ i, (L3680Cert.wq i).toQ ≤ (L3680W i).toQ := rad2W_le _

theorem L3680W_nonneg : ∀ i, 0 ≤ (L3680Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3680Wq i).toQ := by fin_cases i <;> norm_num [L3680Wq, QR.toQ]
  exact h

theorem L3680Shape : L3680Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3680Hlo : ∀ i, ((L3680Lo i).toQ : ℝ) ≤ ((L3680Cq i).toQ : ℝ) := by
  intro i
  have h : (L3680Lo i).toQ ≤ (L3680Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3680Hhi : ∀ i, ((L3680Cq i).toQ : ℝ) ≤ ((L3680Hi i).toQ : ℝ) := by
  intro i
  have h : (L3680Cq i).toQ ≤ (L3680Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3680Hwlo : ∀ i, ((L3680Cq i).toQ : ℝ) - ((L3680Lo i).toQ : ℝ) ≤ ((L3680Wq i).toQ : ℝ) := by
  intro i
  have h : (L3680Cq i).toQ - (L3680Lo i).toQ ≤ (L3680Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3680Hwhi : ∀ i, ((L3680Hi i).toQ : ℝ) - ((L3680Cq i).toQ : ℝ) ≤ ((L3680Wq i).toQ : ℝ) := by
  intro i
  have h : (L3680Hi i).toQ - (L3680Cq i).toQ ≤ (L3680Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3680Ctx : NLCtx L3680Cert :=
  mkCtx L3680Cert L3680Hlo L3680Hhi L3680Hwlo L3680Hwhi

/-- **The packed terminal accepts `L3680`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3680Term : pCheckTerm L3680W L3680Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3680TermPos : ∀ x ∈ L3680Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3680Ctx) L3680W_le L3680W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3680Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3680Shape pshapes_len)
    L3680Shape hpos hfoldPS L3680Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3680Bank {x : Fin 6 → ℝ} (hx : x ∈ L3680Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3680TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3681 -/

def L3681Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(58691 : Int), 24999⟩]
def L3681Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3681Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L3681Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L3681Cert : NLICert6 := mkRad2Cert L3681Lo L3681Hi L3681Cq L3681Wq

def L3681W : Fin 6 → PInt := rad2W L3681Cert

theorem L3681W_le : ∀ i, (L3681Cert.wq i).toQ ≤ (L3681W i).toQ := rad2W_le _

theorem L3681W_nonneg : ∀ i, 0 ≤ (L3681Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3681Wq i).toQ := by fin_cases i <;> norm_num [L3681Wq, QR.toQ]
  exact h

theorem L3681Shape : L3681Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3681Hlo : ∀ i, ((L3681Lo i).toQ : ℝ) ≤ ((L3681Cq i).toQ : ℝ) := by
  intro i
  have h : (L3681Lo i).toQ ≤ (L3681Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3681Hhi : ∀ i, ((L3681Cq i).toQ : ℝ) ≤ ((L3681Hi i).toQ : ℝ) := by
  intro i
  have h : (L3681Cq i).toQ ≤ (L3681Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3681Hwlo : ∀ i, ((L3681Cq i).toQ : ℝ) - ((L3681Lo i).toQ : ℝ) ≤ ((L3681Wq i).toQ : ℝ) := by
  intro i
  have h : (L3681Cq i).toQ - (L3681Lo i).toQ ≤ (L3681Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3681Hwhi : ∀ i, ((L3681Hi i).toQ : ℝ) - ((L3681Cq i).toQ : ℝ) ≤ ((L3681Wq i).toQ : ℝ) := by
  intro i
  have h : (L3681Hi i).toQ - (L3681Cq i).toQ ≤ (L3681Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3681Ctx : NLCtx L3681Cert :=
  mkCtx L3681Cert L3681Hlo L3681Hhi L3681Hwlo L3681Hwhi

/-- **The packed terminal accepts `L3681`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3681Term : pCheckTerm L3681W L3681Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3681TermPos : ∀ x ∈ L3681Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3681Ctx) L3681W_le L3681W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3681Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3681Shape pshapes_len)
    L3681Shape hpos hfoldPS L3681Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3681Bank {x : Fin 6 → ℝ} (hx : x ∈ L3681Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3681TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3682 -/

def L3682Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3682Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3682Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3682Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3682Cert : NLICert6 := mkRad2Cert L3682Lo L3682Hi L3682Cq L3682Wq

def L3682W : Fin 6 → PInt := rad2W L3682Cert

theorem L3682W_le : ∀ i, (L3682Cert.wq i).toQ ≤ (L3682W i).toQ := rad2W_le _

theorem L3682W_nonneg : ∀ i, 0 ≤ (L3682Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3682Wq i).toQ := by fin_cases i <;> norm_num [L3682Wq, QR.toQ]
  exact h

theorem L3682Shape : L3682Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3682Hlo : ∀ i, ((L3682Lo i).toQ : ℝ) ≤ ((L3682Cq i).toQ : ℝ) := by
  intro i
  have h : (L3682Lo i).toQ ≤ (L3682Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3682Hhi : ∀ i, ((L3682Cq i).toQ : ℝ) ≤ ((L3682Hi i).toQ : ℝ) := by
  intro i
  have h : (L3682Cq i).toQ ≤ (L3682Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3682Hwlo : ∀ i, ((L3682Cq i).toQ : ℝ) - ((L3682Lo i).toQ : ℝ) ≤ ((L3682Wq i).toQ : ℝ) := by
  intro i
  have h : (L3682Cq i).toQ - (L3682Lo i).toQ ≤ (L3682Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3682Hwhi : ∀ i, ((L3682Hi i).toQ : ℝ) - ((L3682Cq i).toQ : ℝ) ≤ ((L3682Wq i).toQ : ℝ) := by
  intro i
  have h : (L3682Hi i).toQ - (L3682Cq i).toQ ≤ (L3682Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3682Ctx : NLCtx L3682Cert :=
  mkCtx L3682Cert L3682Hlo L3682Hhi L3682Hwlo L3682Hwhi

/-- **The packed terminal accepts `L3682`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3682Term : pCheckTerm L3682W L3682Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3682TermPos : ∀ x ∈ L3682Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3682Ctx) L3682W_le L3682W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3682Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3682Shape pshapes_len)
    L3682Shape hpos hfoldPS L3682Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3682Bank {x : Fin 6 → ℝ} (hx : x ∈ L3682Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3682TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3683 -/

def L3683Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3683Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3683Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3683Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3683Cert : NLICert6 := mkRad2Cert L3683Lo L3683Hi L3683Cq L3683Wq

def L3683W : Fin 6 → PInt := rad2W L3683Cert

theorem L3683W_le : ∀ i, (L3683Cert.wq i).toQ ≤ (L3683W i).toQ := rad2W_le _

theorem L3683W_nonneg : ∀ i, 0 ≤ (L3683Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3683Wq i).toQ := by fin_cases i <;> norm_num [L3683Wq, QR.toQ]
  exact h

theorem L3683Shape : L3683Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3683Hlo : ∀ i, ((L3683Lo i).toQ : ℝ) ≤ ((L3683Cq i).toQ : ℝ) := by
  intro i
  have h : (L3683Lo i).toQ ≤ (L3683Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3683Hhi : ∀ i, ((L3683Cq i).toQ : ℝ) ≤ ((L3683Hi i).toQ : ℝ) := by
  intro i
  have h : (L3683Cq i).toQ ≤ (L3683Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3683Hwlo : ∀ i, ((L3683Cq i).toQ : ℝ) - ((L3683Lo i).toQ : ℝ) ≤ ((L3683Wq i).toQ : ℝ) := by
  intro i
  have h : (L3683Cq i).toQ - (L3683Lo i).toQ ≤ (L3683Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3683Hwhi : ∀ i, ((L3683Hi i).toQ : ℝ) - ((L3683Cq i).toQ : ℝ) ≤ ((L3683Wq i).toQ : ℝ) := by
  intro i
  have h : (L3683Hi i).toQ - (L3683Cq i).toQ ≤ (L3683Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3683Ctx : NLCtx L3683Cert :=
  mkCtx L3683Cert L3683Hlo L3683Hhi L3683Hwlo L3683Hwhi

/-- **The packed terminal accepts `L3683`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3683Term : pCheckTerm L3683W L3683Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3683TermPos : ∀ x ∈ L3683Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3683Ctx) L3683W_le L3683W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3683Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3683Shape pshapes_len)
    L3683Shape hpos hfoldPS L3683Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3683Bank {x : Fin 6 → ℝ} (hx : x ∈ L3683Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3683TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3684 -/

def L3684Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3684Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(58691 : Int), 24999⟩]
def L3684Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L3684Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L3684Cert : NLICert6 := mkRad2Cert L3684Lo L3684Hi L3684Cq L3684Wq

def L3684W : Fin 6 → PInt := rad2W L3684Cert

theorem L3684W_le : ∀ i, (L3684Cert.wq i).toQ ≤ (L3684W i).toQ := rad2W_le _

theorem L3684W_nonneg : ∀ i, 0 ≤ (L3684Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3684Wq i).toQ := by fin_cases i <;> norm_num [L3684Wq, QR.toQ]
  exact h

theorem L3684Shape : L3684Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3684Hlo : ∀ i, ((L3684Lo i).toQ : ℝ) ≤ ((L3684Cq i).toQ : ℝ) := by
  intro i
  have h : (L3684Lo i).toQ ≤ (L3684Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3684Hhi : ∀ i, ((L3684Cq i).toQ : ℝ) ≤ ((L3684Hi i).toQ : ℝ) := by
  intro i
  have h : (L3684Cq i).toQ ≤ (L3684Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3684Hwlo : ∀ i, ((L3684Cq i).toQ : ℝ) - ((L3684Lo i).toQ : ℝ) ≤ ((L3684Wq i).toQ : ℝ) := by
  intro i
  have h : (L3684Cq i).toQ - (L3684Lo i).toQ ≤ (L3684Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3684Hwhi : ∀ i, ((L3684Hi i).toQ : ℝ) - ((L3684Cq i).toQ : ℝ) ≤ ((L3684Wq i).toQ : ℝ) := by
  intro i
  have h : (L3684Hi i).toQ - (L3684Cq i).toQ ≤ (L3684Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3684Ctx : NLCtx L3684Cert :=
  mkCtx L3684Cert L3684Hlo L3684Hhi L3684Hwlo L3684Hwhi

/-- **The packed terminal accepts `L3684`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3684Term : pCheckTerm L3684W L3684Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3684TermPos : ∀ x ∈ L3684Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3684Ctx) L3684W_le L3684W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3684Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3684Shape pshapes_len)
    L3684Shape hpos hfoldPS L3684Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3684Bank {x : Fin 6 → ℝ} (hx : x ∈ L3684Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3684TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3685 -/

def L3685Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3685Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3685Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L3685Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L3685Cert : NLICert6 := mkRad2Cert L3685Lo L3685Hi L3685Cq L3685Wq

def L3685W : Fin 6 → PInt := rad2W L3685Cert

theorem L3685W_le : ∀ i, (L3685Cert.wq i).toQ ≤ (L3685W i).toQ := rad2W_le _

theorem L3685W_nonneg : ∀ i, 0 ≤ (L3685Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3685Wq i).toQ := by fin_cases i <;> norm_num [L3685Wq, QR.toQ]
  exact h

theorem L3685Shape : L3685Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3685Hlo : ∀ i, ((L3685Lo i).toQ : ℝ) ≤ ((L3685Cq i).toQ : ℝ) := by
  intro i
  have h : (L3685Lo i).toQ ≤ (L3685Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3685Hhi : ∀ i, ((L3685Cq i).toQ : ℝ) ≤ ((L3685Hi i).toQ : ℝ) := by
  intro i
  have h : (L3685Cq i).toQ ≤ (L3685Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3685Hwlo : ∀ i, ((L3685Cq i).toQ : ℝ) - ((L3685Lo i).toQ : ℝ) ≤ ((L3685Wq i).toQ : ℝ) := by
  intro i
  have h : (L3685Cq i).toQ - (L3685Lo i).toQ ≤ (L3685Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3685Hwhi : ∀ i, ((L3685Hi i).toQ : ℝ) - ((L3685Cq i).toQ : ℝ) ≤ ((L3685Wq i).toQ : ℝ) := by
  intro i
  have h : (L3685Hi i).toQ - (L3685Cq i).toQ ≤ (L3685Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3685Ctx : NLCtx L3685Cert :=
  mkCtx L3685Cert L3685Hlo L3685Hhi L3685Hwlo L3685Hwhi

/-- **The packed terminal accepts `L3685`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3685Term : pCheckTerm L3685W L3685Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3685TermPos : ∀ x ∈ L3685Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3685Ctx) L3685W_le L3685W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3685Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3685Shape pshapes_len)
    L3685Shape hpos hfoldPS L3685Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3685Bank {x : Fin 6 → ℝ} (hx : x ∈ L3685Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3685TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3686 -/

def L3686Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3686Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3686Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def L3686Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3686Cert : NLICert6 := mkRad2Cert L3686Lo L3686Hi L3686Cq L3686Wq

def L3686W : Fin 6 → PInt := rad2W L3686Cert

theorem L3686W_le : ∀ i, (L3686Cert.wq i).toQ ≤ (L3686W i).toQ := rad2W_le _

theorem L3686W_nonneg : ∀ i, 0 ≤ (L3686Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3686Wq i).toQ := by fin_cases i <;> norm_num [L3686Wq, QR.toQ]
  exact h

theorem L3686Shape : L3686Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3686Hlo : ∀ i, ((L3686Lo i).toQ : ℝ) ≤ ((L3686Cq i).toQ : ℝ) := by
  intro i
  have h : (L3686Lo i).toQ ≤ (L3686Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3686Hhi : ∀ i, ((L3686Cq i).toQ : ℝ) ≤ ((L3686Hi i).toQ : ℝ) := by
  intro i
  have h : (L3686Cq i).toQ ≤ (L3686Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3686Hwlo : ∀ i, ((L3686Cq i).toQ : ℝ) - ((L3686Lo i).toQ : ℝ) ≤ ((L3686Wq i).toQ : ℝ) := by
  intro i
  have h : (L3686Cq i).toQ - (L3686Lo i).toQ ≤ (L3686Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3686Hwhi : ∀ i, ((L3686Hi i).toQ : ℝ) - ((L3686Cq i).toQ : ℝ) ≤ ((L3686Wq i).toQ : ℝ) := by
  intro i
  have h : (L3686Hi i).toQ - (L3686Cq i).toQ ≤ (L3686Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3686Ctx : NLCtx L3686Cert :=
  mkCtx L3686Cert L3686Hlo L3686Hhi L3686Hwlo L3686Hwhi

/-- **The packed terminal accepts `L3686`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3686Term : pCheckTerm L3686W L3686Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3686TermPos : ∀ x ∈ L3686Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3686Ctx) L3686W_le L3686W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3686Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3686Shape pshapes_len)
    L3686Shape hpos hfoldPS L3686Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3686Bank {x : Fin 6 → ℝ} (hx : x ∈ L3686Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3686TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3687 -/

def L3687Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3687Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3687Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def L3687Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3687Cert : NLICert6 := mkRad2Cert L3687Lo L3687Hi L3687Cq L3687Wq

def L3687W : Fin 6 → PInt := rad2W L3687Cert

theorem L3687W_le : ∀ i, (L3687Cert.wq i).toQ ≤ (L3687W i).toQ := rad2W_le _

theorem L3687W_nonneg : ∀ i, 0 ≤ (L3687Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3687Wq i).toQ := by fin_cases i <;> norm_num [L3687Wq, QR.toQ]
  exact h

theorem L3687Shape : L3687Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3687Hlo : ∀ i, ((L3687Lo i).toQ : ℝ) ≤ ((L3687Cq i).toQ : ℝ) := by
  intro i
  have h : (L3687Lo i).toQ ≤ (L3687Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3687Hhi : ∀ i, ((L3687Cq i).toQ : ℝ) ≤ ((L3687Hi i).toQ : ℝ) := by
  intro i
  have h : (L3687Cq i).toQ ≤ (L3687Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3687Hwlo : ∀ i, ((L3687Cq i).toQ : ℝ) - ((L3687Lo i).toQ : ℝ) ≤ ((L3687Wq i).toQ : ℝ) := by
  intro i
  have h : (L3687Cq i).toQ - (L3687Lo i).toQ ≤ (L3687Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3687Hwhi : ∀ i, ((L3687Hi i).toQ : ℝ) - ((L3687Cq i).toQ : ℝ) ≤ ((L3687Wq i).toQ : ℝ) := by
  intro i
  have h : (L3687Hi i).toQ - (L3687Cq i).toQ ≤ (L3687Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3687Ctx : NLCtx L3687Cert :=
  mkCtx L3687Cert L3687Hlo L3687Hhi L3687Hwlo L3687Hwhi

/-- **The packed terminal accepts `L3687`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3687Term : pCheckTerm L3687W L3687Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3687TermPos : ∀ x ∈ L3687Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3687Ctx) L3687W_le L3687W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3687Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3687Shape pshapes_len)
    L3687Shape hpos hfoldPS L3687Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3687Bank {x : Fin 6 → ℝ} (hx : x ∈ L3687Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3687TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3688 -/

def L3688Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3688Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(58691 : Int), 24999⟩]
def L3688Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L3688Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L3688Cert : NLICert6 := mkRad2Cert L3688Lo L3688Hi L3688Cq L3688Wq

def L3688W : Fin 6 → PInt := rad2W L3688Cert

theorem L3688W_le : ∀ i, (L3688Cert.wq i).toQ ≤ (L3688W i).toQ := rad2W_le _

theorem L3688W_nonneg : ∀ i, 0 ≤ (L3688Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3688Wq i).toQ := by fin_cases i <;> norm_num [L3688Wq, QR.toQ]
  exact h

theorem L3688Shape : L3688Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3688Hlo : ∀ i, ((L3688Lo i).toQ : ℝ) ≤ ((L3688Cq i).toQ : ℝ) := by
  intro i
  have h : (L3688Lo i).toQ ≤ (L3688Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3688Hhi : ∀ i, ((L3688Cq i).toQ : ℝ) ≤ ((L3688Hi i).toQ : ℝ) := by
  intro i
  have h : (L3688Cq i).toQ ≤ (L3688Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3688Hwlo : ∀ i, ((L3688Cq i).toQ : ℝ) - ((L3688Lo i).toQ : ℝ) ≤ ((L3688Wq i).toQ : ℝ) := by
  intro i
  have h : (L3688Cq i).toQ - (L3688Lo i).toQ ≤ (L3688Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3688Hwhi : ∀ i, ((L3688Hi i).toQ : ℝ) - ((L3688Cq i).toQ : ℝ) ≤ ((L3688Wq i).toQ : ℝ) := by
  intro i
  have h : (L3688Hi i).toQ - (L3688Cq i).toQ ≤ (L3688Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3688Ctx : NLCtx L3688Cert :=
  mkCtx L3688Cert L3688Hlo L3688Hhi L3688Hwlo L3688Hwhi

/-- **The packed terminal accepts `L3688`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3688Term : pCheckTerm L3688W L3688Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3688TermPos : ∀ x ∈ L3688Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3688Ctx) L3688W_le L3688W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3688Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3688Shape pshapes_len)
    L3688Shape hpos hfoldPS L3688Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3688Bank {x : Fin 6 → ℝ} (hx : x ∈ L3688Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3688TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3689 -/

def L3689Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3689Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3689Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L3689Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L3689Cert : NLICert6 := mkRad2Cert L3689Lo L3689Hi L3689Cq L3689Wq

def L3689W : Fin 6 → PInt := rad2W L3689Cert

theorem L3689W_le : ∀ i, (L3689Cert.wq i).toQ ≤ (L3689W i).toQ := rad2W_le _

theorem L3689W_nonneg : ∀ i, 0 ≤ (L3689Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3689Wq i).toQ := by fin_cases i <;> norm_num [L3689Wq, QR.toQ]
  exact h

theorem L3689Shape : L3689Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3689Hlo : ∀ i, ((L3689Lo i).toQ : ℝ) ≤ ((L3689Cq i).toQ : ℝ) := by
  intro i
  have h : (L3689Lo i).toQ ≤ (L3689Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3689Hhi : ∀ i, ((L3689Cq i).toQ : ℝ) ≤ ((L3689Hi i).toQ : ℝ) := by
  intro i
  have h : (L3689Cq i).toQ ≤ (L3689Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3689Hwlo : ∀ i, ((L3689Cq i).toQ : ℝ) - ((L3689Lo i).toQ : ℝ) ≤ ((L3689Wq i).toQ : ℝ) := by
  intro i
  have h : (L3689Cq i).toQ - (L3689Lo i).toQ ≤ (L3689Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3689Hwhi : ∀ i, ((L3689Hi i).toQ : ℝ) - ((L3689Cq i).toQ : ℝ) ≤ ((L3689Wq i).toQ : ℝ) := by
  intro i
  have h : (L3689Hi i).toQ - (L3689Cq i).toQ ≤ (L3689Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3689Ctx : NLCtx L3689Cert :=
  mkCtx L3689Cert L3689Hlo L3689Hhi L3689Hwlo L3689Hwhi

/-- **The packed terminal accepts `L3689`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3689Term : pCheckTerm L3689W L3689Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3689TermPos : ∀ x ∈ L3689Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3689Ctx) L3689W_le L3689W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3689Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3689Shape pshapes_len)
    L3689Shape hpos hfoldPS L3689Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3689Bank {x : Fin 6 → ℝ} (hx : x ∈ L3689Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3689TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3690 -/

def L3690Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3690Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(58691 : Int), 24999⟩]
def L3690Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L3690Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L3690Cert : NLICert6 := mkRad2Cert L3690Lo L3690Hi L3690Cq L3690Wq

def L3690W : Fin 6 → PInt := rad2W L3690Cert

theorem L3690W_le : ∀ i, (L3690Cert.wq i).toQ ≤ (L3690W i).toQ := rad2W_le _

theorem L3690W_nonneg : ∀ i, 0 ≤ (L3690Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3690Wq i).toQ := by fin_cases i <;> norm_num [L3690Wq, QR.toQ]
  exact h

theorem L3690Shape : L3690Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3690Hlo : ∀ i, ((L3690Lo i).toQ : ℝ) ≤ ((L3690Cq i).toQ : ℝ) := by
  intro i
  have h : (L3690Lo i).toQ ≤ (L3690Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3690Hhi : ∀ i, ((L3690Cq i).toQ : ℝ) ≤ ((L3690Hi i).toQ : ℝ) := by
  intro i
  have h : (L3690Cq i).toQ ≤ (L3690Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3690Hwlo : ∀ i, ((L3690Cq i).toQ : ℝ) - ((L3690Lo i).toQ : ℝ) ≤ ((L3690Wq i).toQ : ℝ) := by
  intro i
  have h : (L3690Cq i).toQ - (L3690Lo i).toQ ≤ (L3690Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3690Hwhi : ∀ i, ((L3690Hi i).toQ : ℝ) - ((L3690Cq i).toQ : ℝ) ≤ ((L3690Wq i).toQ : ℝ) := by
  intro i
  have h : (L3690Hi i).toQ - (L3690Cq i).toQ ≤ (L3690Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3690Ctx : NLCtx L3690Cert :=
  mkCtx L3690Cert L3690Hlo L3690Hhi L3690Hwlo L3690Hwhi

/-- **The packed terminal accepts `L3690`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3690Term : pCheckTerm L3690W L3690Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3690TermPos : ∀ x ∈ L3690Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3690Ctx) L3690W_le L3690W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3690Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3690Shape pshapes_len)
    L3690Shape hpos hfoldPS L3690Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3690Bank {x : Fin 6 → ℝ} (hx : x ∈ L3690Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3690TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3691 -/

def L3691Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3691Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3691Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L3691Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L3691Cert : NLICert6 := mkRad2Cert L3691Lo L3691Hi L3691Cq L3691Wq

def L3691W : Fin 6 → PInt := rad2W L3691Cert

theorem L3691W_le : ∀ i, (L3691Cert.wq i).toQ ≤ (L3691W i).toQ := rad2W_le _

theorem L3691W_nonneg : ∀ i, 0 ≤ (L3691Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3691Wq i).toQ := by fin_cases i <;> norm_num [L3691Wq, QR.toQ]
  exact h

theorem L3691Shape : L3691Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3691Hlo : ∀ i, ((L3691Lo i).toQ : ℝ) ≤ ((L3691Cq i).toQ : ℝ) := by
  intro i
  have h : (L3691Lo i).toQ ≤ (L3691Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3691Hhi : ∀ i, ((L3691Cq i).toQ : ℝ) ≤ ((L3691Hi i).toQ : ℝ) := by
  intro i
  have h : (L3691Cq i).toQ ≤ (L3691Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3691Hwlo : ∀ i, ((L3691Cq i).toQ : ℝ) - ((L3691Lo i).toQ : ℝ) ≤ ((L3691Wq i).toQ : ℝ) := by
  intro i
  have h : (L3691Cq i).toQ - (L3691Lo i).toQ ≤ (L3691Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3691Hwhi : ∀ i, ((L3691Hi i).toQ : ℝ) - ((L3691Cq i).toQ : ℝ) ≤ ((L3691Wq i).toQ : ℝ) := by
  intro i
  have h : (L3691Hi i).toQ - (L3691Cq i).toQ ≤ (L3691Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3691Ctx : NLCtx L3691Cert :=
  mkCtx L3691Cert L3691Hlo L3691Hhi L3691Hwlo L3691Hwhi

/-- **The packed terminal accepts `L3691`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3691Term : pCheckTerm L3691W L3691Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3691TermPos : ∀ x ∈ L3691Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3691Ctx) L3691W_le L3691W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3691Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3691Shape pshapes_len)
    L3691Shape hpos hfoldPS L3691Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3691Bank {x : Fin 6 → ℝ} (hx : x ∈ L3691Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3691TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3692 -/

def L3692Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3692Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3692Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def L3692Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3692Cert : NLICert6 := mkRad2Cert L3692Lo L3692Hi L3692Cq L3692Wq

def L3692W : Fin 6 → PInt := rad2W L3692Cert

theorem L3692W_le : ∀ i, (L3692Cert.wq i).toQ ≤ (L3692W i).toQ := rad2W_le _

theorem L3692W_nonneg : ∀ i, 0 ≤ (L3692Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3692Wq i).toQ := by fin_cases i <;> norm_num [L3692Wq, QR.toQ]
  exact h

theorem L3692Shape : L3692Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3692Hlo : ∀ i, ((L3692Lo i).toQ : ℝ) ≤ ((L3692Cq i).toQ : ℝ) := by
  intro i
  have h : (L3692Lo i).toQ ≤ (L3692Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3692Hhi : ∀ i, ((L3692Cq i).toQ : ℝ) ≤ ((L3692Hi i).toQ : ℝ) := by
  intro i
  have h : (L3692Cq i).toQ ≤ (L3692Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3692Hwlo : ∀ i, ((L3692Cq i).toQ : ℝ) - ((L3692Lo i).toQ : ℝ) ≤ ((L3692Wq i).toQ : ℝ) := by
  intro i
  have h : (L3692Cq i).toQ - (L3692Lo i).toQ ≤ (L3692Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3692Hwhi : ∀ i, ((L3692Hi i).toQ : ℝ) - ((L3692Cq i).toQ : ℝ) ≤ ((L3692Wq i).toQ : ℝ) := by
  intro i
  have h : (L3692Hi i).toQ - (L3692Cq i).toQ ≤ (L3692Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3692Ctx : NLCtx L3692Cert :=
  mkCtx L3692Cert L3692Hlo L3692Hhi L3692Hwlo L3692Hwhi

/-- **The packed terminal accepts `L3692`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3692Term : pCheckTerm L3692W L3692Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3692TermPos : ∀ x ∈ L3692Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3692Ctx) L3692W_le L3692W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3692Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3692Shape pshapes_len)
    L3692Shape hpos hfoldPS L3692Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3692Bank {x : Fin 6 → ℝ} (hx : x ∈ L3692Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3692TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3693 -/

def L3693Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3693Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3693Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def L3693Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3693Cert : NLICert6 := mkRad2Cert L3693Lo L3693Hi L3693Cq L3693Wq

def L3693W : Fin 6 → PInt := rad2W L3693Cert

theorem L3693W_le : ∀ i, (L3693Cert.wq i).toQ ≤ (L3693W i).toQ := rad2W_le _

theorem L3693W_nonneg : ∀ i, 0 ≤ (L3693Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3693Wq i).toQ := by fin_cases i <;> norm_num [L3693Wq, QR.toQ]
  exact h

theorem L3693Shape : L3693Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3693Hlo : ∀ i, ((L3693Lo i).toQ : ℝ) ≤ ((L3693Cq i).toQ : ℝ) := by
  intro i
  have h : (L3693Lo i).toQ ≤ (L3693Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3693Hhi : ∀ i, ((L3693Cq i).toQ : ℝ) ≤ ((L3693Hi i).toQ : ℝ) := by
  intro i
  have h : (L3693Cq i).toQ ≤ (L3693Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3693Hwlo : ∀ i, ((L3693Cq i).toQ : ℝ) - ((L3693Lo i).toQ : ℝ) ≤ ((L3693Wq i).toQ : ℝ) := by
  intro i
  have h : (L3693Cq i).toQ - (L3693Lo i).toQ ≤ (L3693Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3693Hwhi : ∀ i, ((L3693Hi i).toQ : ℝ) - ((L3693Cq i).toQ : ℝ) ≤ ((L3693Wq i).toQ : ℝ) := by
  intro i
  have h : (L3693Hi i).toQ - (L3693Cq i).toQ ≤ (L3693Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3693Ctx : NLCtx L3693Cert :=
  mkCtx L3693Cert L3693Hlo L3693Hhi L3693Hwlo L3693Hwhi

/-- **The packed terminal accepts `L3693`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3693Term : pCheckTerm L3693W L3693Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3693TermPos : ∀ x ∈ L3693Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3693Ctx) L3693W_le L3693W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3693Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3693Shape pshapes_len)
    L3693Shape hpos hfoldPS L3693Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3693Bank {x : Fin 6 → ℝ} (hx : x ∈ L3693Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3693TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3694 -/

def L3694Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3694Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3694Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3694Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3694Cert : NLICert6 := mkRad2Cert L3694Lo L3694Hi L3694Cq L3694Wq

def L3694W : Fin 6 → PInt := rad2W L3694Cert

theorem L3694W_le : ∀ i, (L3694Cert.wq i).toQ ≤ (L3694W i).toQ := rad2W_le _

theorem L3694W_nonneg : ∀ i, 0 ≤ (L3694Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3694Wq i).toQ := by fin_cases i <;> norm_num [L3694Wq, QR.toQ]
  exact h

theorem L3694Shape : L3694Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3694Hlo : ∀ i, ((L3694Lo i).toQ : ℝ) ≤ ((L3694Cq i).toQ : ℝ) := by
  intro i
  have h : (L3694Lo i).toQ ≤ (L3694Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3694Hhi : ∀ i, ((L3694Cq i).toQ : ℝ) ≤ ((L3694Hi i).toQ : ℝ) := by
  intro i
  have h : (L3694Cq i).toQ ≤ (L3694Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3694Hwlo : ∀ i, ((L3694Cq i).toQ : ℝ) - ((L3694Lo i).toQ : ℝ) ≤ ((L3694Wq i).toQ : ℝ) := by
  intro i
  have h : (L3694Cq i).toQ - (L3694Lo i).toQ ≤ (L3694Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3694Hwhi : ∀ i, ((L3694Hi i).toQ : ℝ) - ((L3694Cq i).toQ : ℝ) ≤ ((L3694Wq i).toQ : ℝ) := by
  intro i
  have h : (L3694Hi i).toQ - (L3694Cq i).toQ ≤ (L3694Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3694Ctx : NLCtx L3694Cert :=
  mkCtx L3694Cert L3694Hlo L3694Hhi L3694Hwlo L3694Hwhi

/-- **The packed terminal accepts `L3694`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3694Term : pCheckTerm L3694W L3694Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3694TermPos : ∀ x ∈ L3694Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3694Ctx) L3694W_le L3694W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3694Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3694Shape pshapes_len)
    L3694Shape hpos hfoldPS L3694Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3694Bank {x : Fin 6 → ℝ} (hx : x ∈ L3694Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3694TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3695 -/

def L3695Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3695Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3695Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3695Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3695Cert : NLICert6 := mkRad2Cert L3695Lo L3695Hi L3695Cq L3695Wq

def L3695W : Fin 6 → PInt := rad2W L3695Cert

theorem L3695W_le : ∀ i, (L3695Cert.wq i).toQ ≤ (L3695W i).toQ := rad2W_le _

theorem L3695W_nonneg : ∀ i, 0 ≤ (L3695Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3695Wq i).toQ := by fin_cases i <;> norm_num [L3695Wq, QR.toQ]
  exact h

theorem L3695Shape : L3695Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3695Hlo : ∀ i, ((L3695Lo i).toQ : ℝ) ≤ ((L3695Cq i).toQ : ℝ) := by
  intro i
  have h : (L3695Lo i).toQ ≤ (L3695Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3695Hhi : ∀ i, ((L3695Cq i).toQ : ℝ) ≤ ((L3695Hi i).toQ : ℝ) := by
  intro i
  have h : (L3695Cq i).toQ ≤ (L3695Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3695Hwlo : ∀ i, ((L3695Cq i).toQ : ℝ) - ((L3695Lo i).toQ : ℝ) ≤ ((L3695Wq i).toQ : ℝ) := by
  intro i
  have h : (L3695Cq i).toQ - (L3695Lo i).toQ ≤ (L3695Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3695Hwhi : ∀ i, ((L3695Hi i).toQ : ℝ) - ((L3695Cq i).toQ : ℝ) ≤ ((L3695Wq i).toQ : ℝ) := by
  intro i
  have h : (L3695Hi i).toQ - (L3695Cq i).toQ ≤ (L3695Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3695Ctx : NLCtx L3695Cert :=
  mkCtx L3695Cert L3695Hlo L3695Hhi L3695Hwlo L3695Hwhi

/-- **The packed terminal accepts `L3695`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3695Term : pCheckTerm L3695W L3695Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3695TermPos : ∀ x ∈ L3695Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3695Ctx) L3695W_le L3695W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3695Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3695Shape pshapes_len)
    L3695Shape hpos hfoldPS L3695Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3695Bank {x : Fin 6 → ℝ} (hx : x ∈ L3695Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3695TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
