/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_067 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1072 -/

def L1072Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1072Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1072Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1072Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1072Cert : NLICert6 := mkRad2Cert L1072Lo L1072Hi L1072Cq L1072Wq

def L1072W : Fin 6 → PInt := rad2W L1072Cert

theorem L1072W_le : ∀ i, (L1072Cert.wq i).toQ ≤ (L1072W i).toQ := rad2W_le _

theorem L1072W_nonneg : ∀ i, 0 ≤ (L1072Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1072Wq i).toQ := by fin_cases i <;> norm_num [L1072Wq, QR.toQ]
  exact h

theorem L1072Shape : L1072Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1072Hlo : ∀ i, ((L1072Lo i).toQ : ℝ) ≤ ((L1072Cq i).toQ : ℝ) := by
  intro i
  have h : (L1072Lo i).toQ ≤ (L1072Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1072Hhi : ∀ i, ((L1072Cq i).toQ : ℝ) ≤ ((L1072Hi i).toQ : ℝ) := by
  intro i
  have h : (L1072Cq i).toQ ≤ (L1072Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1072Hwlo : ∀ i, ((L1072Cq i).toQ : ℝ) - ((L1072Lo i).toQ : ℝ) ≤ ((L1072Wq i).toQ : ℝ) := by
  intro i
  have h : (L1072Cq i).toQ - (L1072Lo i).toQ ≤ (L1072Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1072Hwhi : ∀ i, ((L1072Hi i).toQ : ℝ) - ((L1072Cq i).toQ : ℝ) ≤ ((L1072Wq i).toQ : ℝ) := by
  intro i
  have h : (L1072Hi i).toQ - (L1072Cq i).toQ ≤ (L1072Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1072Ctx : NLCtx L1072Cert :=
  mkCtx L1072Cert L1072Hlo L1072Hhi L1072Hwlo L1072Hwhi

/-- **The packed terminal accepts `L1072`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1072Term : pCheckTerm L1072W L1072Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1072TermPos : ∀ x ∈ L1072Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1072Ctx) L1072W_le L1072W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1072Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1072Shape pshapes_len)
    L1072Shape hpos hfoldPS L1072Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1072Bank {x : Fin 6 → ℝ} (hx : x ∈ L1072Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1072TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1073 -/

def L1073Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1073Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1073Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1073Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1073Cert : NLICert6 := mkRad2Cert L1073Lo L1073Hi L1073Cq L1073Wq

def L1073W : Fin 6 → PInt := rad2W L1073Cert

theorem L1073W_le : ∀ i, (L1073Cert.wq i).toQ ≤ (L1073W i).toQ := rad2W_le _

theorem L1073W_nonneg : ∀ i, 0 ≤ (L1073Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1073Wq i).toQ := by fin_cases i <;> norm_num [L1073Wq, QR.toQ]
  exact h

theorem L1073Shape : L1073Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1073Hlo : ∀ i, ((L1073Lo i).toQ : ℝ) ≤ ((L1073Cq i).toQ : ℝ) := by
  intro i
  have h : (L1073Lo i).toQ ≤ (L1073Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1073Hhi : ∀ i, ((L1073Cq i).toQ : ℝ) ≤ ((L1073Hi i).toQ : ℝ) := by
  intro i
  have h : (L1073Cq i).toQ ≤ (L1073Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1073Hwlo : ∀ i, ((L1073Cq i).toQ : ℝ) - ((L1073Lo i).toQ : ℝ) ≤ ((L1073Wq i).toQ : ℝ) := by
  intro i
  have h : (L1073Cq i).toQ - (L1073Lo i).toQ ≤ (L1073Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1073Hwhi : ∀ i, ((L1073Hi i).toQ : ℝ) - ((L1073Cq i).toQ : ℝ) ≤ ((L1073Wq i).toQ : ℝ) := by
  intro i
  have h : (L1073Hi i).toQ - (L1073Cq i).toQ ≤ (L1073Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1073Ctx : NLCtx L1073Cert :=
  mkCtx L1073Cert L1073Hlo L1073Hhi L1073Hwlo L1073Hwhi

/-- **The packed terminal accepts `L1073`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1073Term : pCheckTerm L1073W L1073Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1073TermPos : ∀ x ∈ L1073Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1073Ctx) L1073W_le L1073W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1073Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1073Shape pshapes_len)
    L1073Shape hpos hfoldPS L1073Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1073Bank {x : Fin 6 → ℝ} (hx : x ∈ L1073Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1073TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1074 -/

def L1074Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1074Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1074Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1074Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1074Cert : NLICert6 := mkRad2Cert L1074Lo L1074Hi L1074Cq L1074Wq

def L1074W : Fin 6 → PInt := rad2W L1074Cert

theorem L1074W_le : ∀ i, (L1074Cert.wq i).toQ ≤ (L1074W i).toQ := rad2W_le _

theorem L1074W_nonneg : ∀ i, 0 ≤ (L1074Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1074Wq i).toQ := by fin_cases i <;> norm_num [L1074Wq, QR.toQ]
  exact h

theorem L1074Shape : L1074Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1074Hlo : ∀ i, ((L1074Lo i).toQ : ℝ) ≤ ((L1074Cq i).toQ : ℝ) := by
  intro i
  have h : (L1074Lo i).toQ ≤ (L1074Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1074Hhi : ∀ i, ((L1074Cq i).toQ : ℝ) ≤ ((L1074Hi i).toQ : ℝ) := by
  intro i
  have h : (L1074Cq i).toQ ≤ (L1074Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1074Hwlo : ∀ i, ((L1074Cq i).toQ : ℝ) - ((L1074Lo i).toQ : ℝ) ≤ ((L1074Wq i).toQ : ℝ) := by
  intro i
  have h : (L1074Cq i).toQ - (L1074Lo i).toQ ≤ (L1074Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1074Hwhi : ∀ i, ((L1074Hi i).toQ : ℝ) - ((L1074Cq i).toQ : ℝ) ≤ ((L1074Wq i).toQ : ℝ) := by
  intro i
  have h : (L1074Hi i).toQ - (L1074Cq i).toQ ≤ (L1074Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1074Ctx : NLCtx L1074Cert :=
  mkCtx L1074Cert L1074Hlo L1074Hhi L1074Hwlo L1074Hwhi

/-- **The packed terminal accepts `L1074`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1074Term : pCheckTerm L1074W L1074Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1074TermPos : ∀ x ∈ L1074Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1074Ctx) L1074W_le L1074W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1074Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1074Shape pshapes_len)
    L1074Shape hpos hfoldPS L1074Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1074Bank {x : Fin 6 → ℝ} (hx : x ∈ L1074Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1074TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1075 -/

def L1075Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1075Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1075Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1075Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1075Cert : NLICert6 := mkRad2Cert L1075Lo L1075Hi L1075Cq L1075Wq

def L1075W : Fin 6 → PInt := rad2W L1075Cert

theorem L1075W_le : ∀ i, (L1075Cert.wq i).toQ ≤ (L1075W i).toQ := rad2W_le _

theorem L1075W_nonneg : ∀ i, 0 ≤ (L1075Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1075Wq i).toQ := by fin_cases i <;> norm_num [L1075Wq, QR.toQ]
  exact h

theorem L1075Shape : L1075Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1075Hlo : ∀ i, ((L1075Lo i).toQ : ℝ) ≤ ((L1075Cq i).toQ : ℝ) := by
  intro i
  have h : (L1075Lo i).toQ ≤ (L1075Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1075Hhi : ∀ i, ((L1075Cq i).toQ : ℝ) ≤ ((L1075Hi i).toQ : ℝ) := by
  intro i
  have h : (L1075Cq i).toQ ≤ (L1075Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1075Hwlo : ∀ i, ((L1075Cq i).toQ : ℝ) - ((L1075Lo i).toQ : ℝ) ≤ ((L1075Wq i).toQ : ℝ) := by
  intro i
  have h : (L1075Cq i).toQ - (L1075Lo i).toQ ≤ (L1075Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1075Hwhi : ∀ i, ((L1075Hi i).toQ : ℝ) - ((L1075Cq i).toQ : ℝ) ≤ ((L1075Wq i).toQ : ℝ) := by
  intro i
  have h : (L1075Hi i).toQ - (L1075Cq i).toQ ≤ (L1075Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1075Ctx : NLCtx L1075Cert :=
  mkCtx L1075Cert L1075Hlo L1075Hhi L1075Hwlo L1075Hwhi

/-- **The packed terminal accepts `L1075`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1075Term : pCheckTerm L1075W L1075Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1075TermPos : ∀ x ∈ L1075Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1075Ctx) L1075W_le L1075W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1075Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1075Shape pshapes_len)
    L1075Shape hpos hfoldPS L1075Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1075Bank {x : Fin 6 → ℝ} (hx : x ∈ L1075Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1075TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1076 -/

def L1076Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1076Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1076Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1076Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1076Cert : NLICert6 := mkRad2Cert L1076Lo L1076Hi L1076Cq L1076Wq

def L1076W : Fin 6 → PInt := rad2W L1076Cert

theorem L1076W_le : ∀ i, (L1076Cert.wq i).toQ ≤ (L1076W i).toQ := rad2W_le _

theorem L1076W_nonneg : ∀ i, 0 ≤ (L1076Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1076Wq i).toQ := by fin_cases i <;> norm_num [L1076Wq, QR.toQ]
  exact h

theorem L1076Shape : L1076Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1076Hlo : ∀ i, ((L1076Lo i).toQ : ℝ) ≤ ((L1076Cq i).toQ : ℝ) := by
  intro i
  have h : (L1076Lo i).toQ ≤ (L1076Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1076Hhi : ∀ i, ((L1076Cq i).toQ : ℝ) ≤ ((L1076Hi i).toQ : ℝ) := by
  intro i
  have h : (L1076Cq i).toQ ≤ (L1076Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1076Hwlo : ∀ i, ((L1076Cq i).toQ : ℝ) - ((L1076Lo i).toQ : ℝ) ≤ ((L1076Wq i).toQ : ℝ) := by
  intro i
  have h : (L1076Cq i).toQ - (L1076Lo i).toQ ≤ (L1076Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1076Hwhi : ∀ i, ((L1076Hi i).toQ : ℝ) - ((L1076Cq i).toQ : ℝ) ≤ ((L1076Wq i).toQ : ℝ) := by
  intro i
  have h : (L1076Hi i).toQ - (L1076Cq i).toQ ≤ (L1076Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1076Ctx : NLCtx L1076Cert :=
  mkCtx L1076Cert L1076Hlo L1076Hhi L1076Hwlo L1076Hwhi

/-- **The packed terminal accepts `L1076`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1076Term : pCheckTerm L1076W L1076Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1076TermPos : ∀ x ∈ L1076Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1076Ctx) L1076W_le L1076W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1076Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1076Shape pshapes_len)
    L1076Shape hpos hfoldPS L1076Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1076Bank {x : Fin 6 → ℝ} (hx : x ∈ L1076Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1076TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1077 -/

def L1077Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1077Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1077Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1077Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1077Cert : NLICert6 := mkRad2Cert L1077Lo L1077Hi L1077Cq L1077Wq

def L1077W : Fin 6 → PInt := rad2W L1077Cert

theorem L1077W_le : ∀ i, (L1077Cert.wq i).toQ ≤ (L1077W i).toQ := rad2W_le _

theorem L1077W_nonneg : ∀ i, 0 ≤ (L1077Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1077Wq i).toQ := by fin_cases i <;> norm_num [L1077Wq, QR.toQ]
  exact h

theorem L1077Shape : L1077Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1077Hlo : ∀ i, ((L1077Lo i).toQ : ℝ) ≤ ((L1077Cq i).toQ : ℝ) := by
  intro i
  have h : (L1077Lo i).toQ ≤ (L1077Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1077Hhi : ∀ i, ((L1077Cq i).toQ : ℝ) ≤ ((L1077Hi i).toQ : ℝ) := by
  intro i
  have h : (L1077Cq i).toQ ≤ (L1077Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1077Hwlo : ∀ i, ((L1077Cq i).toQ : ℝ) - ((L1077Lo i).toQ : ℝ) ≤ ((L1077Wq i).toQ : ℝ) := by
  intro i
  have h : (L1077Cq i).toQ - (L1077Lo i).toQ ≤ (L1077Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1077Hwhi : ∀ i, ((L1077Hi i).toQ : ℝ) - ((L1077Cq i).toQ : ℝ) ≤ ((L1077Wq i).toQ : ℝ) := by
  intro i
  have h : (L1077Hi i).toQ - (L1077Cq i).toQ ≤ (L1077Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1077Ctx : NLCtx L1077Cert :=
  mkCtx L1077Cert L1077Hlo L1077Hhi L1077Hwlo L1077Hwhi

/-- **The packed terminal accepts `L1077`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1077Term : pCheckTerm L1077W L1077Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1077TermPos : ∀ x ∈ L1077Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1077Ctx) L1077W_le L1077W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1077Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1077Shape pshapes_len)
    L1077Shape hpos hfoldPS L1077Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1077Bank {x : Fin 6 → ℝ} (hx : x ∈ L1077Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1077TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1078 -/

def L1078Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1078Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L1078Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(402897 : Int), 199999⟩]
def L1078Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1078Cert : NLICert6 := mkRad2Cert L1078Lo L1078Hi L1078Cq L1078Wq

def L1078W : Fin 6 → PInt := rad2W L1078Cert

theorem L1078W_le : ∀ i, (L1078Cert.wq i).toQ ≤ (L1078W i).toQ := rad2W_le _

theorem L1078W_nonneg : ∀ i, 0 ≤ (L1078Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1078Wq i).toQ := by fin_cases i <;> norm_num [L1078Wq, QR.toQ]
  exact h

theorem L1078Shape : L1078Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1078Hlo : ∀ i, ((L1078Lo i).toQ : ℝ) ≤ ((L1078Cq i).toQ : ℝ) := by
  intro i
  have h : (L1078Lo i).toQ ≤ (L1078Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1078Hhi : ∀ i, ((L1078Cq i).toQ : ℝ) ≤ ((L1078Hi i).toQ : ℝ) := by
  intro i
  have h : (L1078Cq i).toQ ≤ (L1078Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1078Hwlo : ∀ i, ((L1078Cq i).toQ : ℝ) - ((L1078Lo i).toQ : ℝ) ≤ ((L1078Wq i).toQ : ℝ) := by
  intro i
  have h : (L1078Cq i).toQ - (L1078Lo i).toQ ≤ (L1078Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1078Hwhi : ∀ i, ((L1078Hi i).toQ : ℝ) - ((L1078Cq i).toQ : ℝ) ≤ ((L1078Wq i).toQ : ℝ) := by
  intro i
  have h : (L1078Hi i).toQ - (L1078Cq i).toQ ≤ (L1078Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1078Ctx : NLCtx L1078Cert :=
  mkCtx L1078Cert L1078Hlo L1078Hhi L1078Hwlo L1078Hwhi

/-- **The packed terminal accepts `L1078`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1078Term : pCheckTerm L1078W L1078Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1078TermPos : ∀ x ∈ L1078Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1078Ctx) L1078W_le L1078W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1078Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1078Shape pshapes_len)
    L1078Shape hpos hfoldPS L1078Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1078Bank {x : Fin 6 → ℝ} (hx : x ∈ L1078Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1078TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1079 -/

def L1079Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L1079Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1079Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(408691 : Int), 199999⟩]
def L1079Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1079Cert : NLICert6 := mkRad2Cert L1079Lo L1079Hi L1079Cq L1079Wq

def L1079W : Fin 6 → PInt := rad2W L1079Cert

theorem L1079W_le : ∀ i, (L1079Cert.wq i).toQ ≤ (L1079W i).toQ := rad2W_le _

theorem L1079W_nonneg : ∀ i, 0 ≤ (L1079Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1079Wq i).toQ := by fin_cases i <;> norm_num [L1079Wq, QR.toQ]
  exact h

theorem L1079Shape : L1079Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1079Hlo : ∀ i, ((L1079Lo i).toQ : ℝ) ≤ ((L1079Cq i).toQ : ℝ) := by
  intro i
  have h : (L1079Lo i).toQ ≤ (L1079Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1079Hhi : ∀ i, ((L1079Cq i).toQ : ℝ) ≤ ((L1079Hi i).toQ : ℝ) := by
  intro i
  have h : (L1079Cq i).toQ ≤ (L1079Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1079Hwlo : ∀ i, ((L1079Cq i).toQ : ℝ) - ((L1079Lo i).toQ : ℝ) ≤ ((L1079Wq i).toQ : ℝ) := by
  intro i
  have h : (L1079Cq i).toQ - (L1079Lo i).toQ ≤ (L1079Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1079Hwhi : ∀ i, ((L1079Hi i).toQ : ℝ) - ((L1079Cq i).toQ : ℝ) ≤ ((L1079Wq i).toQ : ℝ) := by
  intro i
  have h : (L1079Hi i).toQ - (L1079Cq i).toQ ≤ (L1079Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1079Ctx : NLCtx L1079Cert :=
  mkCtx L1079Cert L1079Hlo L1079Hhi L1079Hwlo L1079Hwhi

/-- **The packed terminal accepts `L1079`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1079Term : pCheckTerm L1079W L1079Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1079TermPos : ∀ x ∈ L1079Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1079Ctx) L1079W_le L1079W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1079Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1079Shape pshapes_len)
    L1079Shape hpos hfoldPS L1079Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1079Bank {x : Fin 6 → ℝ} (hx : x ∈ L1079Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1079TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1080 -/

def L1080Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1080Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1080Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1080Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1080Cert : NLICert6 := mkRad2Cert L1080Lo L1080Hi L1080Cq L1080Wq

def L1080W : Fin 6 → PInt := rad2W L1080Cert

theorem L1080W_le : ∀ i, (L1080Cert.wq i).toQ ≤ (L1080W i).toQ := rad2W_le _

theorem L1080W_nonneg : ∀ i, 0 ≤ (L1080Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1080Wq i).toQ := by fin_cases i <;> norm_num [L1080Wq, QR.toQ]
  exact h

theorem L1080Shape : L1080Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1080Hlo : ∀ i, ((L1080Lo i).toQ : ℝ) ≤ ((L1080Cq i).toQ : ℝ) := by
  intro i
  have h : (L1080Lo i).toQ ≤ (L1080Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1080Hhi : ∀ i, ((L1080Cq i).toQ : ℝ) ≤ ((L1080Hi i).toQ : ℝ) := by
  intro i
  have h : (L1080Cq i).toQ ≤ (L1080Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1080Hwlo : ∀ i, ((L1080Cq i).toQ : ℝ) - ((L1080Lo i).toQ : ℝ) ≤ ((L1080Wq i).toQ : ℝ) := by
  intro i
  have h : (L1080Cq i).toQ - (L1080Lo i).toQ ≤ (L1080Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1080Hwhi : ∀ i, ((L1080Hi i).toQ : ℝ) - ((L1080Cq i).toQ : ℝ) ≤ ((L1080Wq i).toQ : ℝ) := by
  intro i
  have h : (L1080Hi i).toQ - (L1080Cq i).toQ ≤ (L1080Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1080Ctx : NLCtx L1080Cert :=
  mkCtx L1080Cert L1080Hlo L1080Hhi L1080Hwlo L1080Hwhi

/-- **The packed terminal accepts `L1080`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1080Term : pCheckTerm L1080W L1080Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1080TermPos : ∀ x ∈ L1080Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1080Ctx) L1080W_le L1080W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1080Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1080Shape pshapes_len)
    L1080Shape hpos hfoldPS L1080Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1080Bank {x : Fin 6 → ℝ} (hx : x ∈ L1080Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1080TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1081 -/

def L1081Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1081Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1081Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1081Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1081Cert : NLICert6 := mkRad2Cert L1081Lo L1081Hi L1081Cq L1081Wq

def L1081W : Fin 6 → PInt := rad2W L1081Cert

theorem L1081W_le : ∀ i, (L1081Cert.wq i).toQ ≤ (L1081W i).toQ := rad2W_le _

theorem L1081W_nonneg : ∀ i, 0 ≤ (L1081Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1081Wq i).toQ := by fin_cases i <;> norm_num [L1081Wq, QR.toQ]
  exact h

theorem L1081Shape : L1081Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1081Hlo : ∀ i, ((L1081Lo i).toQ : ℝ) ≤ ((L1081Cq i).toQ : ℝ) := by
  intro i
  have h : (L1081Lo i).toQ ≤ (L1081Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1081Hhi : ∀ i, ((L1081Cq i).toQ : ℝ) ≤ ((L1081Hi i).toQ : ℝ) := by
  intro i
  have h : (L1081Cq i).toQ ≤ (L1081Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1081Hwlo : ∀ i, ((L1081Cq i).toQ : ℝ) - ((L1081Lo i).toQ : ℝ) ≤ ((L1081Wq i).toQ : ℝ) := by
  intro i
  have h : (L1081Cq i).toQ - (L1081Lo i).toQ ≤ (L1081Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1081Hwhi : ∀ i, ((L1081Hi i).toQ : ℝ) - ((L1081Cq i).toQ : ℝ) ≤ ((L1081Wq i).toQ : ℝ) := by
  intro i
  have h : (L1081Hi i).toQ - (L1081Cq i).toQ ≤ (L1081Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1081Ctx : NLCtx L1081Cert :=
  mkCtx L1081Cert L1081Hlo L1081Hhi L1081Hwlo L1081Hwhi

/-- **The packed terminal accepts `L1081`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1081Term : pCheckTerm L1081W L1081Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1081TermPos : ∀ x ∈ L1081Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1081Ctx) L1081W_le L1081W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1081Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1081Shape pshapes_len)
    L1081Shape hpos hfoldPS L1081Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1081Bank {x : Fin 6 → ℝ} (hx : x ∈ L1081Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1081TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1082 -/

def L1082Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1082Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1082Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1082Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1082Cert : NLICert6 := mkRad2Cert L1082Lo L1082Hi L1082Cq L1082Wq

def L1082W : Fin 6 → PInt := rad2W L1082Cert

theorem L1082W_le : ∀ i, (L1082Cert.wq i).toQ ≤ (L1082W i).toQ := rad2W_le _

theorem L1082W_nonneg : ∀ i, 0 ≤ (L1082Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1082Wq i).toQ := by fin_cases i <;> norm_num [L1082Wq, QR.toQ]
  exact h

theorem L1082Shape : L1082Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1082Hlo : ∀ i, ((L1082Lo i).toQ : ℝ) ≤ ((L1082Cq i).toQ : ℝ) := by
  intro i
  have h : (L1082Lo i).toQ ≤ (L1082Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1082Hhi : ∀ i, ((L1082Cq i).toQ : ℝ) ≤ ((L1082Hi i).toQ : ℝ) := by
  intro i
  have h : (L1082Cq i).toQ ≤ (L1082Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1082Hwlo : ∀ i, ((L1082Cq i).toQ : ℝ) - ((L1082Lo i).toQ : ℝ) ≤ ((L1082Wq i).toQ : ℝ) := by
  intro i
  have h : (L1082Cq i).toQ - (L1082Lo i).toQ ≤ (L1082Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1082Hwhi : ∀ i, ((L1082Hi i).toQ : ℝ) - ((L1082Cq i).toQ : ℝ) ≤ ((L1082Wq i).toQ : ℝ) := by
  intro i
  have h : (L1082Hi i).toQ - (L1082Cq i).toQ ≤ (L1082Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1082Ctx : NLCtx L1082Cert :=
  mkCtx L1082Cert L1082Hlo L1082Hhi L1082Hwlo L1082Hwhi

/-- **The packed terminal accepts `L1082`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1082Term : pCheckTerm L1082W L1082Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1082TermPos : ∀ x ∈ L1082Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1082Ctx) L1082W_le L1082W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1082Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1082Shape pshapes_len)
    L1082Shape hpos hfoldPS L1082Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1082Bank {x : Fin 6 → ℝ} (hx : x ∈ L1082Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1082TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1083 -/

def L1083Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1083Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L1083Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(402897 : Int), 199999⟩]
def L1083Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1083Cert : NLICert6 := mkRad2Cert L1083Lo L1083Hi L1083Cq L1083Wq

def L1083W : Fin 6 → PInt := rad2W L1083Cert

theorem L1083W_le : ∀ i, (L1083Cert.wq i).toQ ≤ (L1083W i).toQ := rad2W_le _

theorem L1083W_nonneg : ∀ i, 0 ≤ (L1083Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1083Wq i).toQ := by fin_cases i <;> norm_num [L1083Wq, QR.toQ]
  exact h

theorem L1083Shape : L1083Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1083Hlo : ∀ i, ((L1083Lo i).toQ : ℝ) ≤ ((L1083Cq i).toQ : ℝ) := by
  intro i
  have h : (L1083Lo i).toQ ≤ (L1083Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1083Hhi : ∀ i, ((L1083Cq i).toQ : ℝ) ≤ ((L1083Hi i).toQ : ℝ) := by
  intro i
  have h : (L1083Cq i).toQ ≤ (L1083Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1083Hwlo : ∀ i, ((L1083Cq i).toQ : ℝ) - ((L1083Lo i).toQ : ℝ) ≤ ((L1083Wq i).toQ : ℝ) := by
  intro i
  have h : (L1083Cq i).toQ - (L1083Lo i).toQ ≤ (L1083Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1083Hwhi : ∀ i, ((L1083Hi i).toQ : ℝ) - ((L1083Cq i).toQ : ℝ) ≤ ((L1083Wq i).toQ : ℝ) := by
  intro i
  have h : (L1083Hi i).toQ - (L1083Cq i).toQ ≤ (L1083Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1083Ctx : NLCtx L1083Cert :=
  mkCtx L1083Cert L1083Hlo L1083Hhi L1083Hwlo L1083Hwhi

/-- **The packed terminal accepts `L1083`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1083Term : pCheckTerm L1083W L1083Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1083TermPos : ∀ x ∈ L1083Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1083Ctx) L1083W_le L1083W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1083Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1083Shape pshapes_len)
    L1083Shape hpos hfoldPS L1083Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1083Bank {x : Fin 6 → ℝ} (hx : x ∈ L1083Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1083TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1084 -/

def L1084Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L1084Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1084Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(408691 : Int), 199999⟩]
def L1084Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1084Cert : NLICert6 := mkRad2Cert L1084Lo L1084Hi L1084Cq L1084Wq

def L1084W : Fin 6 → PInt := rad2W L1084Cert

theorem L1084W_le : ∀ i, (L1084Cert.wq i).toQ ≤ (L1084W i).toQ := rad2W_le _

theorem L1084W_nonneg : ∀ i, 0 ≤ (L1084Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1084Wq i).toQ := by fin_cases i <;> norm_num [L1084Wq, QR.toQ]
  exact h

theorem L1084Shape : L1084Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1084Hlo : ∀ i, ((L1084Lo i).toQ : ℝ) ≤ ((L1084Cq i).toQ : ℝ) := by
  intro i
  have h : (L1084Lo i).toQ ≤ (L1084Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1084Hhi : ∀ i, ((L1084Cq i).toQ : ℝ) ≤ ((L1084Hi i).toQ : ℝ) := by
  intro i
  have h : (L1084Cq i).toQ ≤ (L1084Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1084Hwlo : ∀ i, ((L1084Cq i).toQ : ℝ) - ((L1084Lo i).toQ : ℝ) ≤ ((L1084Wq i).toQ : ℝ) := by
  intro i
  have h : (L1084Cq i).toQ - (L1084Lo i).toQ ≤ (L1084Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1084Hwhi : ∀ i, ((L1084Hi i).toQ : ℝ) - ((L1084Cq i).toQ : ℝ) ≤ ((L1084Wq i).toQ : ℝ) := by
  intro i
  have h : (L1084Hi i).toQ - (L1084Cq i).toQ ≤ (L1084Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1084Ctx : NLCtx L1084Cert :=
  mkCtx L1084Cert L1084Hlo L1084Hhi L1084Hwlo L1084Hwhi

/-- **The packed terminal accepts `L1084`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1084Term : pCheckTerm L1084W L1084Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1084TermPos : ∀ x ∈ L1084Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1084Ctx) L1084W_le L1084W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1084Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1084Shape pshapes_len)
    L1084Shape hpos hfoldPS L1084Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1084Bank {x : Fin 6 → ℝ} (hx : x ∈ L1084Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1084TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1085 -/

def L1085Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1085Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1085Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1085Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1085Cert : NLICert6 := mkRad2Cert L1085Lo L1085Hi L1085Cq L1085Wq

def L1085W : Fin 6 → PInt := rad2W L1085Cert

theorem L1085W_le : ∀ i, (L1085Cert.wq i).toQ ≤ (L1085W i).toQ := rad2W_le _

theorem L1085W_nonneg : ∀ i, 0 ≤ (L1085Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1085Wq i).toQ := by fin_cases i <;> norm_num [L1085Wq, QR.toQ]
  exact h

theorem L1085Shape : L1085Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1085Hlo : ∀ i, ((L1085Lo i).toQ : ℝ) ≤ ((L1085Cq i).toQ : ℝ) := by
  intro i
  have h : (L1085Lo i).toQ ≤ (L1085Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1085Hhi : ∀ i, ((L1085Cq i).toQ : ℝ) ≤ ((L1085Hi i).toQ : ℝ) := by
  intro i
  have h : (L1085Cq i).toQ ≤ (L1085Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1085Hwlo : ∀ i, ((L1085Cq i).toQ : ℝ) - ((L1085Lo i).toQ : ℝ) ≤ ((L1085Wq i).toQ : ℝ) := by
  intro i
  have h : (L1085Cq i).toQ - (L1085Lo i).toQ ≤ (L1085Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1085Hwhi : ∀ i, ((L1085Hi i).toQ : ℝ) - ((L1085Cq i).toQ : ℝ) ≤ ((L1085Wq i).toQ : ℝ) := by
  intro i
  have h : (L1085Hi i).toQ - (L1085Cq i).toQ ≤ (L1085Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1085Ctx : NLCtx L1085Cert :=
  mkCtx L1085Cert L1085Hlo L1085Hhi L1085Hwlo L1085Hwhi

/-- **The packed terminal accepts `L1085`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1085Term : pCheckTerm L1085W L1085Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1085TermPos : ∀ x ∈ L1085Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1085Ctx) L1085W_le L1085W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1085Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1085Shape pshapes_len)
    L1085Shape hpos hfoldPS L1085Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1085Bank {x : Fin 6 → ℝ} (hx : x ∈ L1085Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1085TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1086 -/

def L1086Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1086Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1086Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1086Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1086Cert : NLICert6 := mkRad2Cert L1086Lo L1086Hi L1086Cq L1086Wq

def L1086W : Fin 6 → PInt := rad2W L1086Cert

theorem L1086W_le : ∀ i, (L1086Cert.wq i).toQ ≤ (L1086W i).toQ := rad2W_le _

theorem L1086W_nonneg : ∀ i, 0 ≤ (L1086Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1086Wq i).toQ := by fin_cases i <;> norm_num [L1086Wq, QR.toQ]
  exact h

theorem L1086Shape : L1086Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1086Hlo : ∀ i, ((L1086Lo i).toQ : ℝ) ≤ ((L1086Cq i).toQ : ℝ) := by
  intro i
  have h : (L1086Lo i).toQ ≤ (L1086Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1086Hhi : ∀ i, ((L1086Cq i).toQ : ℝ) ≤ ((L1086Hi i).toQ : ℝ) := by
  intro i
  have h : (L1086Cq i).toQ ≤ (L1086Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1086Hwlo : ∀ i, ((L1086Cq i).toQ : ℝ) - ((L1086Lo i).toQ : ℝ) ≤ ((L1086Wq i).toQ : ℝ) := by
  intro i
  have h : (L1086Cq i).toQ - (L1086Lo i).toQ ≤ (L1086Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1086Hwhi : ∀ i, ((L1086Hi i).toQ : ℝ) - ((L1086Cq i).toQ : ℝ) ≤ ((L1086Wq i).toQ : ℝ) := by
  intro i
  have h : (L1086Hi i).toQ - (L1086Cq i).toQ ≤ (L1086Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1086Ctx : NLCtx L1086Cert :=
  mkCtx L1086Cert L1086Hlo L1086Hhi L1086Hwlo L1086Hwhi

/-- **The packed terminal accepts `L1086`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1086Term : pCheckTerm L1086W L1086Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1086TermPos : ∀ x ∈ L1086Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1086Ctx) L1086W_le L1086W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1086Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1086Shape pshapes_len)
    L1086Shape hpos hfoldPS L1086Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1086Bank {x : Fin 6 → ℝ} (hx : x ∈ L1086Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1086TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1087 -/

def L1087Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1087Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1087Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1087Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1087Cert : NLICert6 := mkRad2Cert L1087Lo L1087Hi L1087Cq L1087Wq

def L1087W : Fin 6 → PInt := rad2W L1087Cert

theorem L1087W_le : ∀ i, (L1087Cert.wq i).toQ ≤ (L1087W i).toQ := rad2W_le _

theorem L1087W_nonneg : ∀ i, 0 ≤ (L1087Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1087Wq i).toQ := by fin_cases i <;> norm_num [L1087Wq, QR.toQ]
  exact h

theorem L1087Shape : L1087Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1087Hlo : ∀ i, ((L1087Lo i).toQ : ℝ) ≤ ((L1087Cq i).toQ : ℝ) := by
  intro i
  have h : (L1087Lo i).toQ ≤ (L1087Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1087Hhi : ∀ i, ((L1087Cq i).toQ : ℝ) ≤ ((L1087Hi i).toQ : ℝ) := by
  intro i
  have h : (L1087Cq i).toQ ≤ (L1087Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1087Hwlo : ∀ i, ((L1087Cq i).toQ : ℝ) - ((L1087Lo i).toQ : ℝ) ≤ ((L1087Wq i).toQ : ℝ) := by
  intro i
  have h : (L1087Cq i).toQ - (L1087Lo i).toQ ≤ (L1087Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1087Hwhi : ∀ i, ((L1087Hi i).toQ : ℝ) - ((L1087Cq i).toQ : ℝ) ≤ ((L1087Wq i).toQ : ℝ) := by
  intro i
  have h : (L1087Hi i).toQ - (L1087Cq i).toQ ≤ (L1087Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1087Ctx : NLCtx L1087Cert :=
  mkCtx L1087Cert L1087Hlo L1087Hhi L1087Hwlo L1087Hwhi

/-- **The packed terminal accepts `L1087`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1087Term : pCheckTerm L1087W L1087Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1087TermPos : ∀ x ∈ L1087Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1087Ctx) L1087W_le L1087W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1087Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1087Shape pshapes_len)
    L1087Shape hpos hfoldPS L1087Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1087Bank {x : Fin 6 → ℝ} (hx : x ∈ L1087Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1087TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
