/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_105 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1680 -/

def L1680Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1680Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1680Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1680Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1680Cert : NLICert6 := mkRad2Cert L1680Lo L1680Hi L1680Cq L1680Wq

def L1680W : Fin 6 → PInt := rad2W L1680Cert

theorem L1680W_le : ∀ i, (L1680Cert.wq i).toQ ≤ (L1680W i).toQ := rad2W_le _

theorem L1680W_nonneg : ∀ i, 0 ≤ (L1680Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1680Wq i).toQ := by fin_cases i <;> norm_num [L1680Wq, QR.toQ]
  exact h

theorem L1680Shape : L1680Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1680Hlo : ∀ i, ((L1680Lo i).toQ : ℝ) ≤ ((L1680Cq i).toQ : ℝ) := by
  intro i
  have h : (L1680Lo i).toQ ≤ (L1680Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1680Hhi : ∀ i, ((L1680Cq i).toQ : ℝ) ≤ ((L1680Hi i).toQ : ℝ) := by
  intro i
  have h : (L1680Cq i).toQ ≤ (L1680Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1680Hwlo : ∀ i, ((L1680Cq i).toQ : ℝ) - ((L1680Lo i).toQ : ℝ) ≤ ((L1680Wq i).toQ : ℝ) := by
  intro i
  have h : (L1680Cq i).toQ - (L1680Lo i).toQ ≤ (L1680Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1680Hwhi : ∀ i, ((L1680Hi i).toQ : ℝ) - ((L1680Cq i).toQ : ℝ) ≤ ((L1680Wq i).toQ : ℝ) := by
  intro i
  have h : (L1680Hi i).toQ - (L1680Cq i).toQ ≤ (L1680Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1680Ctx : NLCtx L1680Cert :=
  mkCtx L1680Cert L1680Hlo L1680Hhi L1680Hwlo L1680Hwhi

/-- **The packed terminal accepts `L1680`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1680Term : pCheckTerm L1680W L1680Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1680TermPos : ∀ x ∈ L1680Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1680Ctx) L1680W_le L1680W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1680Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1680Shape pshapes_len)
    L1680Shape hpos hfoldPS L1680Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1680Bank {x : Fin 6 → ℝ} (hx : x ∈ L1680Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1680TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1681 -/

def L1681Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1681Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1681Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1681Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1681Cert : NLICert6 := mkRad2Cert L1681Lo L1681Hi L1681Cq L1681Wq

def L1681W : Fin 6 → PInt := rad2W L1681Cert

theorem L1681W_le : ∀ i, (L1681Cert.wq i).toQ ≤ (L1681W i).toQ := rad2W_le _

theorem L1681W_nonneg : ∀ i, 0 ≤ (L1681Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1681Wq i).toQ := by fin_cases i <;> norm_num [L1681Wq, QR.toQ]
  exact h

theorem L1681Shape : L1681Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1681Hlo : ∀ i, ((L1681Lo i).toQ : ℝ) ≤ ((L1681Cq i).toQ : ℝ) := by
  intro i
  have h : (L1681Lo i).toQ ≤ (L1681Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1681Hhi : ∀ i, ((L1681Cq i).toQ : ℝ) ≤ ((L1681Hi i).toQ : ℝ) := by
  intro i
  have h : (L1681Cq i).toQ ≤ (L1681Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1681Hwlo : ∀ i, ((L1681Cq i).toQ : ℝ) - ((L1681Lo i).toQ : ℝ) ≤ ((L1681Wq i).toQ : ℝ) := by
  intro i
  have h : (L1681Cq i).toQ - (L1681Lo i).toQ ≤ (L1681Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1681Hwhi : ∀ i, ((L1681Hi i).toQ : ℝ) - ((L1681Cq i).toQ : ℝ) ≤ ((L1681Wq i).toQ : ℝ) := by
  intro i
  have h : (L1681Hi i).toQ - (L1681Cq i).toQ ≤ (L1681Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1681Ctx : NLCtx L1681Cert :=
  mkCtx L1681Cert L1681Hlo L1681Hhi L1681Hwlo L1681Hwhi

/-- **The packed terminal accepts `L1681`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1681Term : pCheckTerm L1681W L1681Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1681TermPos : ∀ x ∈ L1681Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1681Ctx) L1681W_le L1681W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1681Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1681Shape pshapes_len)
    L1681Shape hpos hfoldPS L1681Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1681Bank {x : Fin 6 → ℝ} (hx : x ∈ L1681Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1681TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1682 -/

def L1682Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1682Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1682Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1682Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1682Cert : NLICert6 := mkRad2Cert L1682Lo L1682Hi L1682Cq L1682Wq

def L1682W : Fin 6 → PInt := rad2W L1682Cert

theorem L1682W_le : ∀ i, (L1682Cert.wq i).toQ ≤ (L1682W i).toQ := rad2W_le _

theorem L1682W_nonneg : ∀ i, 0 ≤ (L1682Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1682Wq i).toQ := by fin_cases i <;> norm_num [L1682Wq, QR.toQ]
  exact h

theorem L1682Shape : L1682Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1682Hlo : ∀ i, ((L1682Lo i).toQ : ℝ) ≤ ((L1682Cq i).toQ : ℝ) := by
  intro i
  have h : (L1682Lo i).toQ ≤ (L1682Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1682Hhi : ∀ i, ((L1682Cq i).toQ : ℝ) ≤ ((L1682Hi i).toQ : ℝ) := by
  intro i
  have h : (L1682Cq i).toQ ≤ (L1682Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1682Hwlo : ∀ i, ((L1682Cq i).toQ : ℝ) - ((L1682Lo i).toQ : ℝ) ≤ ((L1682Wq i).toQ : ℝ) := by
  intro i
  have h : (L1682Cq i).toQ - (L1682Lo i).toQ ≤ (L1682Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1682Hwhi : ∀ i, ((L1682Hi i).toQ : ℝ) - ((L1682Cq i).toQ : ℝ) ≤ ((L1682Wq i).toQ : ℝ) := by
  intro i
  have h : (L1682Hi i).toQ - (L1682Cq i).toQ ≤ (L1682Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1682Ctx : NLCtx L1682Cert :=
  mkCtx L1682Cert L1682Hlo L1682Hhi L1682Hwlo L1682Hwhi

/-- **The packed terminal accepts `L1682`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1682Term : pCheckTerm L1682W L1682Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1682TermPos : ∀ x ∈ L1682Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1682Ctx) L1682W_le L1682W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1682Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1682Shape pshapes_len)
    L1682Shape hpos hfoldPS L1682Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1682Bank {x : Fin 6 → ℝ} (hx : x ∈ L1682Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1682TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1683 -/

def L1683Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1683Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1683Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1683Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1683Cert : NLICert6 := mkRad2Cert L1683Lo L1683Hi L1683Cq L1683Wq

def L1683W : Fin 6 → PInt := rad2W L1683Cert

theorem L1683W_le : ∀ i, (L1683Cert.wq i).toQ ≤ (L1683W i).toQ := rad2W_le _

theorem L1683W_nonneg : ∀ i, 0 ≤ (L1683Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1683Wq i).toQ := by fin_cases i <;> norm_num [L1683Wq, QR.toQ]
  exact h

theorem L1683Shape : L1683Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1683Hlo : ∀ i, ((L1683Lo i).toQ : ℝ) ≤ ((L1683Cq i).toQ : ℝ) := by
  intro i
  have h : (L1683Lo i).toQ ≤ (L1683Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1683Hhi : ∀ i, ((L1683Cq i).toQ : ℝ) ≤ ((L1683Hi i).toQ : ℝ) := by
  intro i
  have h : (L1683Cq i).toQ ≤ (L1683Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1683Hwlo : ∀ i, ((L1683Cq i).toQ : ℝ) - ((L1683Lo i).toQ : ℝ) ≤ ((L1683Wq i).toQ : ℝ) := by
  intro i
  have h : (L1683Cq i).toQ - (L1683Lo i).toQ ≤ (L1683Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1683Hwhi : ∀ i, ((L1683Hi i).toQ : ℝ) - ((L1683Cq i).toQ : ℝ) ≤ ((L1683Wq i).toQ : ℝ) := by
  intro i
  have h : (L1683Hi i).toQ - (L1683Cq i).toQ ≤ (L1683Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1683Ctx : NLCtx L1683Cert :=
  mkCtx L1683Cert L1683Hlo L1683Hhi L1683Hwlo L1683Hwhi

/-- **The packed terminal accepts `L1683`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1683Term : pCheckTerm L1683W L1683Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1683TermPos : ∀ x ∈ L1683Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1683Ctx) L1683W_le L1683W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1683Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1683Shape pshapes_len)
    L1683Shape hpos hfoldPS L1683Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1683Bank {x : Fin 6 → ℝ} (hx : x ∈ L1683Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1683TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1684 -/

def L1684Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1684Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1684Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1684Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1684Cert : NLICert6 := mkRad2Cert L1684Lo L1684Hi L1684Cq L1684Wq

def L1684W : Fin 6 → PInt := rad2W L1684Cert

theorem L1684W_le : ∀ i, (L1684Cert.wq i).toQ ≤ (L1684W i).toQ := rad2W_le _

theorem L1684W_nonneg : ∀ i, 0 ≤ (L1684Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1684Wq i).toQ := by fin_cases i <;> norm_num [L1684Wq, QR.toQ]
  exact h

theorem L1684Shape : L1684Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1684Hlo : ∀ i, ((L1684Lo i).toQ : ℝ) ≤ ((L1684Cq i).toQ : ℝ) := by
  intro i
  have h : (L1684Lo i).toQ ≤ (L1684Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1684Hhi : ∀ i, ((L1684Cq i).toQ : ℝ) ≤ ((L1684Hi i).toQ : ℝ) := by
  intro i
  have h : (L1684Cq i).toQ ≤ (L1684Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1684Hwlo : ∀ i, ((L1684Cq i).toQ : ℝ) - ((L1684Lo i).toQ : ℝ) ≤ ((L1684Wq i).toQ : ℝ) := by
  intro i
  have h : (L1684Cq i).toQ - (L1684Lo i).toQ ≤ (L1684Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1684Hwhi : ∀ i, ((L1684Hi i).toQ : ℝ) - ((L1684Cq i).toQ : ℝ) ≤ ((L1684Wq i).toQ : ℝ) := by
  intro i
  have h : (L1684Hi i).toQ - (L1684Cq i).toQ ≤ (L1684Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1684Ctx : NLCtx L1684Cert :=
  mkCtx L1684Cert L1684Hlo L1684Hhi L1684Hwlo L1684Hwhi

/-- **The packed terminal accepts `L1684`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1684Term : pCheckTerm L1684W L1684Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1684TermPos : ∀ x ∈ L1684Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1684Ctx) L1684W_le L1684W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1684Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1684Shape pshapes_len)
    L1684Shape hpos hfoldPS L1684Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1684Bank {x : Fin 6 → ℝ} (hx : x ∈ L1684Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1684TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1685 -/

def L1685Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1685Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1685Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1685Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1685Cert : NLICert6 := mkRad2Cert L1685Lo L1685Hi L1685Cq L1685Wq

def L1685W : Fin 6 → PInt := rad2W L1685Cert

theorem L1685W_le : ∀ i, (L1685Cert.wq i).toQ ≤ (L1685W i).toQ := rad2W_le _

theorem L1685W_nonneg : ∀ i, 0 ≤ (L1685Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1685Wq i).toQ := by fin_cases i <;> norm_num [L1685Wq, QR.toQ]
  exact h

theorem L1685Shape : L1685Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1685Hlo : ∀ i, ((L1685Lo i).toQ : ℝ) ≤ ((L1685Cq i).toQ : ℝ) := by
  intro i
  have h : (L1685Lo i).toQ ≤ (L1685Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1685Hhi : ∀ i, ((L1685Cq i).toQ : ℝ) ≤ ((L1685Hi i).toQ : ℝ) := by
  intro i
  have h : (L1685Cq i).toQ ≤ (L1685Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1685Hwlo : ∀ i, ((L1685Cq i).toQ : ℝ) - ((L1685Lo i).toQ : ℝ) ≤ ((L1685Wq i).toQ : ℝ) := by
  intro i
  have h : (L1685Cq i).toQ - (L1685Lo i).toQ ≤ (L1685Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1685Hwhi : ∀ i, ((L1685Hi i).toQ : ℝ) - ((L1685Cq i).toQ : ℝ) ≤ ((L1685Wq i).toQ : ℝ) := by
  intro i
  have h : (L1685Hi i).toQ - (L1685Cq i).toQ ≤ (L1685Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1685Ctx : NLCtx L1685Cert :=
  mkCtx L1685Cert L1685Hlo L1685Hhi L1685Hwlo L1685Hwhi

/-- **The packed terminal accepts `L1685`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1685Term : pCheckTerm L1685W L1685Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1685TermPos : ∀ x ∈ L1685Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1685Ctx) L1685W_le L1685W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1685Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1685Shape pshapes_len)
    L1685Shape hpos hfoldPS L1685Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1685Bank {x : Fin 6 → ℝ} (hx : x ∈ L1685Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1685TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1686 -/

def L1686Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1686Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1686Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1686Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1686Cert : NLICert6 := mkRad2Cert L1686Lo L1686Hi L1686Cq L1686Wq

def L1686W : Fin 6 → PInt := rad2W L1686Cert

theorem L1686W_le : ∀ i, (L1686Cert.wq i).toQ ≤ (L1686W i).toQ := rad2W_le _

theorem L1686W_nonneg : ∀ i, 0 ≤ (L1686Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1686Wq i).toQ := by fin_cases i <;> norm_num [L1686Wq, QR.toQ]
  exact h

theorem L1686Shape : L1686Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1686Hlo : ∀ i, ((L1686Lo i).toQ : ℝ) ≤ ((L1686Cq i).toQ : ℝ) := by
  intro i
  have h : (L1686Lo i).toQ ≤ (L1686Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1686Hhi : ∀ i, ((L1686Cq i).toQ : ℝ) ≤ ((L1686Hi i).toQ : ℝ) := by
  intro i
  have h : (L1686Cq i).toQ ≤ (L1686Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1686Hwlo : ∀ i, ((L1686Cq i).toQ : ℝ) - ((L1686Lo i).toQ : ℝ) ≤ ((L1686Wq i).toQ : ℝ) := by
  intro i
  have h : (L1686Cq i).toQ - (L1686Lo i).toQ ≤ (L1686Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1686Hwhi : ∀ i, ((L1686Hi i).toQ : ℝ) - ((L1686Cq i).toQ : ℝ) ≤ ((L1686Wq i).toQ : ℝ) := by
  intro i
  have h : (L1686Hi i).toQ - (L1686Cq i).toQ ≤ (L1686Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1686Ctx : NLCtx L1686Cert :=
  mkCtx L1686Cert L1686Hlo L1686Hhi L1686Hwlo L1686Hwhi

/-- **The packed terminal accepts `L1686`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1686Term : pCheckTerm L1686W L1686Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1686TermPos : ∀ x ∈ L1686Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1686Ctx) L1686W_le L1686W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1686Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1686Shape pshapes_len)
    L1686Shape hpos hfoldPS L1686Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1686Bank {x : Fin 6 → ℝ} (hx : x ∈ L1686Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1686TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1687 -/

def L1687Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1687Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1687Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1687Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1687Cert : NLICert6 := mkRad2Cert L1687Lo L1687Hi L1687Cq L1687Wq

def L1687W : Fin 6 → PInt := rad2W L1687Cert

theorem L1687W_le : ∀ i, (L1687Cert.wq i).toQ ≤ (L1687W i).toQ := rad2W_le _

theorem L1687W_nonneg : ∀ i, 0 ≤ (L1687Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1687Wq i).toQ := by fin_cases i <;> norm_num [L1687Wq, QR.toQ]
  exact h

theorem L1687Shape : L1687Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1687Hlo : ∀ i, ((L1687Lo i).toQ : ℝ) ≤ ((L1687Cq i).toQ : ℝ) := by
  intro i
  have h : (L1687Lo i).toQ ≤ (L1687Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1687Hhi : ∀ i, ((L1687Cq i).toQ : ℝ) ≤ ((L1687Hi i).toQ : ℝ) := by
  intro i
  have h : (L1687Cq i).toQ ≤ (L1687Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1687Hwlo : ∀ i, ((L1687Cq i).toQ : ℝ) - ((L1687Lo i).toQ : ℝ) ≤ ((L1687Wq i).toQ : ℝ) := by
  intro i
  have h : (L1687Cq i).toQ - (L1687Lo i).toQ ≤ (L1687Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1687Hwhi : ∀ i, ((L1687Hi i).toQ : ℝ) - ((L1687Cq i).toQ : ℝ) ≤ ((L1687Wq i).toQ : ℝ) := by
  intro i
  have h : (L1687Hi i).toQ - (L1687Cq i).toQ ≤ (L1687Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1687Ctx : NLCtx L1687Cert :=
  mkCtx L1687Cert L1687Hlo L1687Hhi L1687Hwlo L1687Hwhi

/-- **The packed terminal accepts `L1687`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1687Term : pCheckTerm L1687W L1687Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1687TermPos : ∀ x ∈ L1687Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1687Ctx) L1687W_le L1687W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1687Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1687Shape pshapes_len)
    L1687Shape hpos hfoldPS L1687Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1687Bank {x : Fin 6 → ℝ} (hx : x ∈ L1687Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1687TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1688 -/

def L1688Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1688Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1688Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1688Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1688Cert : NLICert6 := mkRad2Cert L1688Lo L1688Hi L1688Cq L1688Wq

def L1688W : Fin 6 → PInt := rad2W L1688Cert

theorem L1688W_le : ∀ i, (L1688Cert.wq i).toQ ≤ (L1688W i).toQ := rad2W_le _

theorem L1688W_nonneg : ∀ i, 0 ≤ (L1688Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1688Wq i).toQ := by fin_cases i <;> norm_num [L1688Wq, QR.toQ]
  exact h

theorem L1688Shape : L1688Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1688Hlo : ∀ i, ((L1688Lo i).toQ : ℝ) ≤ ((L1688Cq i).toQ : ℝ) := by
  intro i
  have h : (L1688Lo i).toQ ≤ (L1688Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1688Hhi : ∀ i, ((L1688Cq i).toQ : ℝ) ≤ ((L1688Hi i).toQ : ℝ) := by
  intro i
  have h : (L1688Cq i).toQ ≤ (L1688Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1688Hwlo : ∀ i, ((L1688Cq i).toQ : ℝ) - ((L1688Lo i).toQ : ℝ) ≤ ((L1688Wq i).toQ : ℝ) := by
  intro i
  have h : (L1688Cq i).toQ - (L1688Lo i).toQ ≤ (L1688Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1688Hwhi : ∀ i, ((L1688Hi i).toQ : ℝ) - ((L1688Cq i).toQ : ℝ) ≤ ((L1688Wq i).toQ : ℝ) := by
  intro i
  have h : (L1688Hi i).toQ - (L1688Cq i).toQ ≤ (L1688Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1688Ctx : NLCtx L1688Cert :=
  mkCtx L1688Cert L1688Hlo L1688Hhi L1688Hwlo L1688Hwhi

/-- **The packed terminal accepts `L1688`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1688Term : pCheckTerm L1688W L1688Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1688TermPos : ∀ x ∈ L1688Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1688Ctx) L1688W_le L1688W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1688Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1688Shape pshapes_len)
    L1688Shape hpos hfoldPS L1688Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1688Bank {x : Fin 6 → ℝ} (hx : x ∈ L1688Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1688TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1689 -/

def L1689Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1689Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1689Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1689Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1689Cert : NLICert6 := mkRad2Cert L1689Lo L1689Hi L1689Cq L1689Wq

def L1689W : Fin 6 → PInt := rad2W L1689Cert

theorem L1689W_le : ∀ i, (L1689Cert.wq i).toQ ≤ (L1689W i).toQ := rad2W_le _

theorem L1689W_nonneg : ∀ i, 0 ≤ (L1689Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1689Wq i).toQ := by fin_cases i <;> norm_num [L1689Wq, QR.toQ]
  exact h

theorem L1689Shape : L1689Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1689Hlo : ∀ i, ((L1689Lo i).toQ : ℝ) ≤ ((L1689Cq i).toQ : ℝ) := by
  intro i
  have h : (L1689Lo i).toQ ≤ (L1689Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1689Hhi : ∀ i, ((L1689Cq i).toQ : ℝ) ≤ ((L1689Hi i).toQ : ℝ) := by
  intro i
  have h : (L1689Cq i).toQ ≤ (L1689Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1689Hwlo : ∀ i, ((L1689Cq i).toQ : ℝ) - ((L1689Lo i).toQ : ℝ) ≤ ((L1689Wq i).toQ : ℝ) := by
  intro i
  have h : (L1689Cq i).toQ - (L1689Lo i).toQ ≤ (L1689Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1689Hwhi : ∀ i, ((L1689Hi i).toQ : ℝ) - ((L1689Cq i).toQ : ℝ) ≤ ((L1689Wq i).toQ : ℝ) := by
  intro i
  have h : (L1689Hi i).toQ - (L1689Cq i).toQ ≤ (L1689Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1689Ctx : NLCtx L1689Cert :=
  mkCtx L1689Cert L1689Hlo L1689Hhi L1689Hwlo L1689Hwhi

/-- **The packed terminal accepts `L1689`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1689Term : pCheckTerm L1689W L1689Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1689TermPos : ∀ x ∈ L1689Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1689Ctx) L1689W_le L1689W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1689Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1689Shape pshapes_len)
    L1689Shape hpos hfoldPS L1689Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1689Bank {x : Fin 6 → ℝ} (hx : x ∈ L1689Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1689TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1690 -/

def L1690Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1690Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1690Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1690Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1690Cert : NLICert6 := mkRad2Cert L1690Lo L1690Hi L1690Cq L1690Wq

def L1690W : Fin 6 → PInt := rad2W L1690Cert

theorem L1690W_le : ∀ i, (L1690Cert.wq i).toQ ≤ (L1690W i).toQ := rad2W_le _

theorem L1690W_nonneg : ∀ i, 0 ≤ (L1690Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1690Wq i).toQ := by fin_cases i <;> norm_num [L1690Wq, QR.toQ]
  exact h

theorem L1690Shape : L1690Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1690Hlo : ∀ i, ((L1690Lo i).toQ : ℝ) ≤ ((L1690Cq i).toQ : ℝ) := by
  intro i
  have h : (L1690Lo i).toQ ≤ (L1690Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1690Hhi : ∀ i, ((L1690Cq i).toQ : ℝ) ≤ ((L1690Hi i).toQ : ℝ) := by
  intro i
  have h : (L1690Cq i).toQ ≤ (L1690Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1690Hwlo : ∀ i, ((L1690Cq i).toQ : ℝ) - ((L1690Lo i).toQ : ℝ) ≤ ((L1690Wq i).toQ : ℝ) := by
  intro i
  have h : (L1690Cq i).toQ - (L1690Lo i).toQ ≤ (L1690Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1690Hwhi : ∀ i, ((L1690Hi i).toQ : ℝ) - ((L1690Cq i).toQ : ℝ) ≤ ((L1690Wq i).toQ : ℝ) := by
  intro i
  have h : (L1690Hi i).toQ - (L1690Cq i).toQ ≤ (L1690Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1690Ctx : NLCtx L1690Cert :=
  mkCtx L1690Cert L1690Hlo L1690Hhi L1690Hwlo L1690Hwhi

/-- **The packed terminal accepts `L1690`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1690Term : pCheckTerm L1690W L1690Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1690TermPos : ∀ x ∈ L1690Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1690Ctx) L1690W_le L1690W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1690Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1690Shape pshapes_len)
    L1690Shape hpos hfoldPS L1690Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1690Bank {x : Fin 6 → ℝ} (hx : x ∈ L1690Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1690TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1691 -/

def L1691Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1691Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1691Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1691Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1691Cert : NLICert6 := mkRad2Cert L1691Lo L1691Hi L1691Cq L1691Wq

def L1691W : Fin 6 → PInt := rad2W L1691Cert

theorem L1691W_le : ∀ i, (L1691Cert.wq i).toQ ≤ (L1691W i).toQ := rad2W_le _

theorem L1691W_nonneg : ∀ i, 0 ≤ (L1691Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1691Wq i).toQ := by fin_cases i <;> norm_num [L1691Wq, QR.toQ]
  exact h

theorem L1691Shape : L1691Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1691Hlo : ∀ i, ((L1691Lo i).toQ : ℝ) ≤ ((L1691Cq i).toQ : ℝ) := by
  intro i
  have h : (L1691Lo i).toQ ≤ (L1691Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1691Hhi : ∀ i, ((L1691Cq i).toQ : ℝ) ≤ ((L1691Hi i).toQ : ℝ) := by
  intro i
  have h : (L1691Cq i).toQ ≤ (L1691Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1691Hwlo : ∀ i, ((L1691Cq i).toQ : ℝ) - ((L1691Lo i).toQ : ℝ) ≤ ((L1691Wq i).toQ : ℝ) := by
  intro i
  have h : (L1691Cq i).toQ - (L1691Lo i).toQ ≤ (L1691Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1691Hwhi : ∀ i, ((L1691Hi i).toQ : ℝ) - ((L1691Cq i).toQ : ℝ) ≤ ((L1691Wq i).toQ : ℝ) := by
  intro i
  have h : (L1691Hi i).toQ - (L1691Cq i).toQ ≤ (L1691Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1691Ctx : NLCtx L1691Cert :=
  mkCtx L1691Cert L1691Hlo L1691Hhi L1691Hwlo L1691Hwhi

/-- **The packed terminal accepts `L1691`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1691Term : pCheckTerm L1691W L1691Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1691TermPos : ∀ x ∈ L1691Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1691Ctx) L1691W_le L1691W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1691Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1691Shape pshapes_len)
    L1691Shape hpos hfoldPS L1691Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1691Bank {x : Fin 6 → ℝ} (hx : x ∈ L1691Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1691TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1692 -/

def L1692Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1692Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1692Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1692Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1692Cert : NLICert6 := mkRad2Cert L1692Lo L1692Hi L1692Cq L1692Wq

def L1692W : Fin 6 → PInt := rad2W L1692Cert

theorem L1692W_le : ∀ i, (L1692Cert.wq i).toQ ≤ (L1692W i).toQ := rad2W_le _

theorem L1692W_nonneg : ∀ i, 0 ≤ (L1692Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1692Wq i).toQ := by fin_cases i <;> norm_num [L1692Wq, QR.toQ]
  exact h

theorem L1692Shape : L1692Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1692Hlo : ∀ i, ((L1692Lo i).toQ : ℝ) ≤ ((L1692Cq i).toQ : ℝ) := by
  intro i
  have h : (L1692Lo i).toQ ≤ (L1692Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1692Hhi : ∀ i, ((L1692Cq i).toQ : ℝ) ≤ ((L1692Hi i).toQ : ℝ) := by
  intro i
  have h : (L1692Cq i).toQ ≤ (L1692Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1692Hwlo : ∀ i, ((L1692Cq i).toQ : ℝ) - ((L1692Lo i).toQ : ℝ) ≤ ((L1692Wq i).toQ : ℝ) := by
  intro i
  have h : (L1692Cq i).toQ - (L1692Lo i).toQ ≤ (L1692Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1692Hwhi : ∀ i, ((L1692Hi i).toQ : ℝ) - ((L1692Cq i).toQ : ℝ) ≤ ((L1692Wq i).toQ : ℝ) := by
  intro i
  have h : (L1692Hi i).toQ - (L1692Cq i).toQ ≤ (L1692Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1692Ctx : NLCtx L1692Cert :=
  mkCtx L1692Cert L1692Hlo L1692Hhi L1692Hwlo L1692Hwhi

/-- **The packed terminal accepts `L1692`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1692Term : pCheckTerm L1692W L1692Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1692TermPos : ∀ x ∈ L1692Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1692Ctx) L1692W_le L1692W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1692Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1692Shape pshapes_len)
    L1692Shape hpos hfoldPS L1692Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1692Bank {x : Fin 6 → ℝ} (hx : x ∈ L1692Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1692TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1693 -/

def L1693Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1693Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1693Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1693Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1693Cert : NLICert6 := mkRad2Cert L1693Lo L1693Hi L1693Cq L1693Wq

def L1693W : Fin 6 → PInt := rad2W L1693Cert

theorem L1693W_le : ∀ i, (L1693Cert.wq i).toQ ≤ (L1693W i).toQ := rad2W_le _

theorem L1693W_nonneg : ∀ i, 0 ≤ (L1693Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1693Wq i).toQ := by fin_cases i <;> norm_num [L1693Wq, QR.toQ]
  exact h

theorem L1693Shape : L1693Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1693Hlo : ∀ i, ((L1693Lo i).toQ : ℝ) ≤ ((L1693Cq i).toQ : ℝ) := by
  intro i
  have h : (L1693Lo i).toQ ≤ (L1693Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1693Hhi : ∀ i, ((L1693Cq i).toQ : ℝ) ≤ ((L1693Hi i).toQ : ℝ) := by
  intro i
  have h : (L1693Cq i).toQ ≤ (L1693Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1693Hwlo : ∀ i, ((L1693Cq i).toQ : ℝ) - ((L1693Lo i).toQ : ℝ) ≤ ((L1693Wq i).toQ : ℝ) := by
  intro i
  have h : (L1693Cq i).toQ - (L1693Lo i).toQ ≤ (L1693Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1693Hwhi : ∀ i, ((L1693Hi i).toQ : ℝ) - ((L1693Cq i).toQ : ℝ) ≤ ((L1693Wq i).toQ : ℝ) := by
  intro i
  have h : (L1693Hi i).toQ - (L1693Cq i).toQ ≤ (L1693Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1693Ctx : NLCtx L1693Cert :=
  mkCtx L1693Cert L1693Hlo L1693Hhi L1693Hwlo L1693Hwhi

/-- **The packed terminal accepts `L1693`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1693Term : pCheckTerm L1693W L1693Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1693TermPos : ∀ x ∈ L1693Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1693Ctx) L1693W_le L1693W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1693Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1693Shape pshapes_len)
    L1693Shape hpos hfoldPS L1693Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1693Bank {x : Fin 6 → ℝ} (hx : x ∈ L1693Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1693TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1694 -/

def L1694Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1694Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1694Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1694Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1694Cert : NLICert6 := mkRad2Cert L1694Lo L1694Hi L1694Cq L1694Wq

def L1694W : Fin 6 → PInt := rad2W L1694Cert

theorem L1694W_le : ∀ i, (L1694Cert.wq i).toQ ≤ (L1694W i).toQ := rad2W_le _

theorem L1694W_nonneg : ∀ i, 0 ≤ (L1694Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1694Wq i).toQ := by fin_cases i <;> norm_num [L1694Wq, QR.toQ]
  exact h

theorem L1694Shape : L1694Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1694Hlo : ∀ i, ((L1694Lo i).toQ : ℝ) ≤ ((L1694Cq i).toQ : ℝ) := by
  intro i
  have h : (L1694Lo i).toQ ≤ (L1694Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1694Hhi : ∀ i, ((L1694Cq i).toQ : ℝ) ≤ ((L1694Hi i).toQ : ℝ) := by
  intro i
  have h : (L1694Cq i).toQ ≤ (L1694Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1694Hwlo : ∀ i, ((L1694Cq i).toQ : ℝ) - ((L1694Lo i).toQ : ℝ) ≤ ((L1694Wq i).toQ : ℝ) := by
  intro i
  have h : (L1694Cq i).toQ - (L1694Lo i).toQ ≤ (L1694Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1694Hwhi : ∀ i, ((L1694Hi i).toQ : ℝ) - ((L1694Cq i).toQ : ℝ) ≤ ((L1694Wq i).toQ : ℝ) := by
  intro i
  have h : (L1694Hi i).toQ - (L1694Cq i).toQ ≤ (L1694Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1694Ctx : NLCtx L1694Cert :=
  mkCtx L1694Cert L1694Hlo L1694Hhi L1694Hwlo L1694Hwhi

/-- **The packed terminal accepts `L1694`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1694Term : pCheckTerm L1694W L1694Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1694TermPos : ∀ x ∈ L1694Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1694Ctx) L1694W_le L1694W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1694Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1694Shape pshapes_len)
    L1694Shape hpos hfoldPS L1694Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1694Bank {x : Fin 6 → ℝ} (hx : x ∈ L1694Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1694TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1695 -/

def L1695Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1695Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1695Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1695Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1695Cert : NLICert6 := mkRad2Cert L1695Lo L1695Hi L1695Cq L1695Wq

def L1695W : Fin 6 → PInt := rad2W L1695Cert

theorem L1695W_le : ∀ i, (L1695Cert.wq i).toQ ≤ (L1695W i).toQ := rad2W_le _

theorem L1695W_nonneg : ∀ i, 0 ≤ (L1695Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1695Wq i).toQ := by fin_cases i <;> norm_num [L1695Wq, QR.toQ]
  exact h

theorem L1695Shape : L1695Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1695Hlo : ∀ i, ((L1695Lo i).toQ : ℝ) ≤ ((L1695Cq i).toQ : ℝ) := by
  intro i
  have h : (L1695Lo i).toQ ≤ (L1695Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1695Hhi : ∀ i, ((L1695Cq i).toQ : ℝ) ≤ ((L1695Hi i).toQ : ℝ) := by
  intro i
  have h : (L1695Cq i).toQ ≤ (L1695Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1695Hwlo : ∀ i, ((L1695Cq i).toQ : ℝ) - ((L1695Lo i).toQ : ℝ) ≤ ((L1695Wq i).toQ : ℝ) := by
  intro i
  have h : (L1695Cq i).toQ - (L1695Lo i).toQ ≤ (L1695Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1695Hwhi : ∀ i, ((L1695Hi i).toQ : ℝ) - ((L1695Cq i).toQ : ℝ) ≤ ((L1695Wq i).toQ : ℝ) := by
  intro i
  have h : (L1695Hi i).toQ - (L1695Cq i).toQ ≤ (L1695Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1695Ctx : NLCtx L1695Cert :=
  mkCtx L1695Cert L1695Hlo L1695Hhi L1695Hwlo L1695Hwhi

/-- **The packed terminal accepts `L1695`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1695Term : pCheckTerm L1695W L1695Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1695TermPos : ∀ x ∈ L1695Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1695Ctx) L1695W_le L1695W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1695Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1695Shape pshapes_len)
    L1695Shape hpos hfoldPS L1695Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1695Bank {x : Fin 6 → ℝ} (hx : x ∈ L1695Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1695TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
