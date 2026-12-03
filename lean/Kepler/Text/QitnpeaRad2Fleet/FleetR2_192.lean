/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_192 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3072 -/

def L3072Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3072Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3072Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3072Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3072Cert : NLICert6 := mkRad2Cert L3072Lo L3072Hi L3072Cq L3072Wq

def L3072W : Fin 6 → PInt := rad2W L3072Cert

theorem L3072W_le : ∀ i, (L3072Cert.wq i).toQ ≤ (L3072W i).toQ := rad2W_le _

theorem L3072W_nonneg : ∀ i, 0 ≤ (L3072Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3072Wq i).toQ := by fin_cases i <;> norm_num [L3072Wq, QR.toQ]
  exact h

theorem L3072Shape : L3072Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3072Hlo : ∀ i, ((L3072Lo i).toQ : ℝ) ≤ ((L3072Cq i).toQ : ℝ) := by
  intro i
  have h : (L3072Lo i).toQ ≤ (L3072Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3072Hhi : ∀ i, ((L3072Cq i).toQ : ℝ) ≤ ((L3072Hi i).toQ : ℝ) := by
  intro i
  have h : (L3072Cq i).toQ ≤ (L3072Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3072Hwlo : ∀ i, ((L3072Cq i).toQ : ℝ) - ((L3072Lo i).toQ : ℝ) ≤ ((L3072Wq i).toQ : ℝ) := by
  intro i
  have h : (L3072Cq i).toQ - (L3072Lo i).toQ ≤ (L3072Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3072Hwhi : ∀ i, ((L3072Hi i).toQ : ℝ) - ((L3072Cq i).toQ : ℝ) ≤ ((L3072Wq i).toQ : ℝ) := by
  intro i
  have h : (L3072Hi i).toQ - (L3072Cq i).toQ ≤ (L3072Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3072Ctx : NLCtx L3072Cert :=
  mkCtx L3072Cert L3072Hlo L3072Hhi L3072Hwlo L3072Hwhi

/-- **The packed terminal accepts `L3072`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3072Term : pCheckTerm L3072W L3072Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3072TermPos : ∀ x ∈ L3072Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3072Ctx) L3072W_le L3072W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3072Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3072Shape pshapes_len)
    L3072Shape hpos hfoldPS L3072Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3072Bank {x : Fin 6 → ℝ} (hx : x ∈ L3072Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3072TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3073 -/

def L3073Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3073Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3073Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3073Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3073Cert : NLICert6 := mkRad2Cert L3073Lo L3073Hi L3073Cq L3073Wq

def L3073W : Fin 6 → PInt := rad2W L3073Cert

theorem L3073W_le : ∀ i, (L3073Cert.wq i).toQ ≤ (L3073W i).toQ := rad2W_le _

theorem L3073W_nonneg : ∀ i, 0 ≤ (L3073Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3073Wq i).toQ := by fin_cases i <;> norm_num [L3073Wq, QR.toQ]
  exact h

theorem L3073Shape : L3073Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3073Hlo : ∀ i, ((L3073Lo i).toQ : ℝ) ≤ ((L3073Cq i).toQ : ℝ) := by
  intro i
  have h : (L3073Lo i).toQ ≤ (L3073Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3073Hhi : ∀ i, ((L3073Cq i).toQ : ℝ) ≤ ((L3073Hi i).toQ : ℝ) := by
  intro i
  have h : (L3073Cq i).toQ ≤ (L3073Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3073Hwlo : ∀ i, ((L3073Cq i).toQ : ℝ) - ((L3073Lo i).toQ : ℝ) ≤ ((L3073Wq i).toQ : ℝ) := by
  intro i
  have h : (L3073Cq i).toQ - (L3073Lo i).toQ ≤ (L3073Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3073Hwhi : ∀ i, ((L3073Hi i).toQ : ℝ) - ((L3073Cq i).toQ : ℝ) ≤ ((L3073Wq i).toQ : ℝ) := by
  intro i
  have h : (L3073Hi i).toQ - (L3073Cq i).toQ ≤ (L3073Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3073Ctx : NLCtx L3073Cert :=
  mkCtx L3073Cert L3073Hlo L3073Hhi L3073Hwlo L3073Hwhi

/-- **The packed terminal accepts `L3073`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3073Term : pCheckTerm L3073W L3073Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3073TermPos : ∀ x ∈ L3073Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3073Ctx) L3073W_le L3073W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3073Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3073Shape pshapes_len)
    L3073Shape hpos hfoldPS L3073Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3073Bank {x : Fin 6 → ℝ} (hx : x ∈ L3073Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3073TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3074 -/

def L3074Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3074Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3074Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3074Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3074Cert : NLICert6 := mkRad2Cert L3074Lo L3074Hi L3074Cq L3074Wq

def L3074W : Fin 6 → PInt := rad2W L3074Cert

theorem L3074W_le : ∀ i, (L3074Cert.wq i).toQ ≤ (L3074W i).toQ := rad2W_le _

theorem L3074W_nonneg : ∀ i, 0 ≤ (L3074Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3074Wq i).toQ := by fin_cases i <;> norm_num [L3074Wq, QR.toQ]
  exact h

theorem L3074Shape : L3074Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3074Hlo : ∀ i, ((L3074Lo i).toQ : ℝ) ≤ ((L3074Cq i).toQ : ℝ) := by
  intro i
  have h : (L3074Lo i).toQ ≤ (L3074Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3074Hhi : ∀ i, ((L3074Cq i).toQ : ℝ) ≤ ((L3074Hi i).toQ : ℝ) := by
  intro i
  have h : (L3074Cq i).toQ ≤ (L3074Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3074Hwlo : ∀ i, ((L3074Cq i).toQ : ℝ) - ((L3074Lo i).toQ : ℝ) ≤ ((L3074Wq i).toQ : ℝ) := by
  intro i
  have h : (L3074Cq i).toQ - (L3074Lo i).toQ ≤ (L3074Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3074Hwhi : ∀ i, ((L3074Hi i).toQ : ℝ) - ((L3074Cq i).toQ : ℝ) ≤ ((L3074Wq i).toQ : ℝ) := by
  intro i
  have h : (L3074Hi i).toQ - (L3074Cq i).toQ ≤ (L3074Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3074Ctx : NLCtx L3074Cert :=
  mkCtx L3074Cert L3074Hlo L3074Hhi L3074Hwlo L3074Hwhi

/-- **The packed terminal accepts `L3074`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3074Term : pCheckTerm L3074W L3074Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3074TermPos : ∀ x ∈ L3074Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3074Ctx) L3074W_le L3074W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3074Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3074Shape pshapes_len)
    L3074Shape hpos hfoldPS L3074Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3074Bank {x : Fin 6 → ℝ} (hx : x ∈ L3074Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3074TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3075 -/

def L3075Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3075Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3075Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L3075Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3075Cert : NLICert6 := mkRad2Cert L3075Lo L3075Hi L3075Cq L3075Wq

def L3075W : Fin 6 → PInt := rad2W L3075Cert

theorem L3075W_le : ∀ i, (L3075Cert.wq i).toQ ≤ (L3075W i).toQ := rad2W_le _

theorem L3075W_nonneg : ∀ i, 0 ≤ (L3075Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3075Wq i).toQ := by fin_cases i <;> norm_num [L3075Wq, QR.toQ]
  exact h

theorem L3075Shape : L3075Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3075Hlo : ∀ i, ((L3075Lo i).toQ : ℝ) ≤ ((L3075Cq i).toQ : ℝ) := by
  intro i
  have h : (L3075Lo i).toQ ≤ (L3075Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3075Hhi : ∀ i, ((L3075Cq i).toQ : ℝ) ≤ ((L3075Hi i).toQ : ℝ) := by
  intro i
  have h : (L3075Cq i).toQ ≤ (L3075Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3075Hwlo : ∀ i, ((L3075Cq i).toQ : ℝ) - ((L3075Lo i).toQ : ℝ) ≤ ((L3075Wq i).toQ : ℝ) := by
  intro i
  have h : (L3075Cq i).toQ - (L3075Lo i).toQ ≤ (L3075Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3075Hwhi : ∀ i, ((L3075Hi i).toQ : ℝ) - ((L3075Cq i).toQ : ℝ) ≤ ((L3075Wq i).toQ : ℝ) := by
  intro i
  have h : (L3075Hi i).toQ - (L3075Cq i).toQ ≤ (L3075Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3075Ctx : NLCtx L3075Cert :=
  mkCtx L3075Cert L3075Hlo L3075Hhi L3075Hwlo L3075Hwhi

/-- **The packed terminal accepts `L3075`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3075Term : pCheckTerm L3075W L3075Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3075TermPos : ∀ x ∈ L3075Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3075Ctx) L3075W_le L3075W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3075Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3075Shape pshapes_len)
    L3075Shape hpos hfoldPS L3075Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3075Bank {x : Fin 6 → ℝ} (hx : x ∈ L3075Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3075TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3076 -/

def L3076Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3076Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3076Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3076Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3076Cert : NLICert6 := mkRad2Cert L3076Lo L3076Hi L3076Cq L3076Wq

def L3076W : Fin 6 → PInt := rad2W L3076Cert

theorem L3076W_le : ∀ i, (L3076Cert.wq i).toQ ≤ (L3076W i).toQ := rad2W_le _

theorem L3076W_nonneg : ∀ i, 0 ≤ (L3076Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3076Wq i).toQ := by fin_cases i <;> norm_num [L3076Wq, QR.toQ]
  exact h

theorem L3076Shape : L3076Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3076Hlo : ∀ i, ((L3076Lo i).toQ : ℝ) ≤ ((L3076Cq i).toQ : ℝ) := by
  intro i
  have h : (L3076Lo i).toQ ≤ (L3076Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3076Hhi : ∀ i, ((L3076Cq i).toQ : ℝ) ≤ ((L3076Hi i).toQ : ℝ) := by
  intro i
  have h : (L3076Cq i).toQ ≤ (L3076Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3076Hwlo : ∀ i, ((L3076Cq i).toQ : ℝ) - ((L3076Lo i).toQ : ℝ) ≤ ((L3076Wq i).toQ : ℝ) := by
  intro i
  have h : (L3076Cq i).toQ - (L3076Lo i).toQ ≤ (L3076Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3076Hwhi : ∀ i, ((L3076Hi i).toQ : ℝ) - ((L3076Cq i).toQ : ℝ) ≤ ((L3076Wq i).toQ : ℝ) := by
  intro i
  have h : (L3076Hi i).toQ - (L3076Cq i).toQ ≤ (L3076Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3076Ctx : NLCtx L3076Cert :=
  mkCtx L3076Cert L3076Hlo L3076Hhi L3076Hwlo L3076Hwhi

/-- **The packed terminal accepts `L3076`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3076Term : pCheckTerm L3076W L3076Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3076TermPos : ∀ x ∈ L3076Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3076Ctx) L3076W_le L3076W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3076Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3076Shape pshapes_len)
    L3076Shape hpos hfoldPS L3076Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3076Bank {x : Fin 6 → ℝ} (hx : x ∈ L3076Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3076TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3077 -/

def L3077Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3077Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3077Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3077Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3077Cert : NLICert6 := mkRad2Cert L3077Lo L3077Hi L3077Cq L3077Wq

def L3077W : Fin 6 → PInt := rad2W L3077Cert

theorem L3077W_le : ∀ i, (L3077Cert.wq i).toQ ≤ (L3077W i).toQ := rad2W_le _

theorem L3077W_nonneg : ∀ i, 0 ≤ (L3077Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3077Wq i).toQ := by fin_cases i <;> norm_num [L3077Wq, QR.toQ]
  exact h

theorem L3077Shape : L3077Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3077Hlo : ∀ i, ((L3077Lo i).toQ : ℝ) ≤ ((L3077Cq i).toQ : ℝ) := by
  intro i
  have h : (L3077Lo i).toQ ≤ (L3077Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3077Hhi : ∀ i, ((L3077Cq i).toQ : ℝ) ≤ ((L3077Hi i).toQ : ℝ) := by
  intro i
  have h : (L3077Cq i).toQ ≤ (L3077Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3077Hwlo : ∀ i, ((L3077Cq i).toQ : ℝ) - ((L3077Lo i).toQ : ℝ) ≤ ((L3077Wq i).toQ : ℝ) := by
  intro i
  have h : (L3077Cq i).toQ - (L3077Lo i).toQ ≤ (L3077Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3077Hwhi : ∀ i, ((L3077Hi i).toQ : ℝ) - ((L3077Cq i).toQ : ℝ) ≤ ((L3077Wq i).toQ : ℝ) := by
  intro i
  have h : (L3077Hi i).toQ - (L3077Cq i).toQ ≤ (L3077Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3077Ctx : NLCtx L3077Cert :=
  mkCtx L3077Cert L3077Hlo L3077Hhi L3077Hwlo L3077Hwhi

/-- **The packed terminal accepts `L3077`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3077Term : pCheckTerm L3077W L3077Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3077TermPos : ∀ x ∈ L3077Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3077Ctx) L3077W_le L3077W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3077Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3077Shape pshapes_len)
    L3077Shape hpos hfoldPS L3077Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3077Bank {x : Fin 6 → ℝ} (hx : x ∈ L3077Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3077TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3078 -/

def L3078Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3078Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3078Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3078Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3078Cert : NLICert6 := mkRad2Cert L3078Lo L3078Hi L3078Cq L3078Wq

def L3078W : Fin 6 → PInt := rad2W L3078Cert

theorem L3078W_le : ∀ i, (L3078Cert.wq i).toQ ≤ (L3078W i).toQ := rad2W_le _

theorem L3078W_nonneg : ∀ i, 0 ≤ (L3078Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3078Wq i).toQ := by fin_cases i <;> norm_num [L3078Wq, QR.toQ]
  exact h

theorem L3078Shape : L3078Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3078Hlo : ∀ i, ((L3078Lo i).toQ : ℝ) ≤ ((L3078Cq i).toQ : ℝ) := by
  intro i
  have h : (L3078Lo i).toQ ≤ (L3078Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3078Hhi : ∀ i, ((L3078Cq i).toQ : ℝ) ≤ ((L3078Hi i).toQ : ℝ) := by
  intro i
  have h : (L3078Cq i).toQ ≤ (L3078Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3078Hwlo : ∀ i, ((L3078Cq i).toQ : ℝ) - ((L3078Lo i).toQ : ℝ) ≤ ((L3078Wq i).toQ : ℝ) := by
  intro i
  have h : (L3078Cq i).toQ - (L3078Lo i).toQ ≤ (L3078Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3078Hwhi : ∀ i, ((L3078Hi i).toQ : ℝ) - ((L3078Cq i).toQ : ℝ) ≤ ((L3078Wq i).toQ : ℝ) := by
  intro i
  have h : (L3078Hi i).toQ - (L3078Cq i).toQ ≤ (L3078Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3078Ctx : NLCtx L3078Cert :=
  mkCtx L3078Cert L3078Hlo L3078Hhi L3078Hwlo L3078Hwhi

/-- **The packed terminal accepts `L3078`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3078Term : pCheckTerm L3078W L3078Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3078TermPos : ∀ x ∈ L3078Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3078Ctx) L3078W_le L3078W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3078Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3078Shape pshapes_len)
    L3078Shape hpos hfoldPS L3078Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3078Bank {x : Fin 6 → ℝ} (hx : x ∈ L3078Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3078TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3079 -/

def L3079Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3079Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3079Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3079Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3079Cert : NLICert6 := mkRad2Cert L3079Lo L3079Hi L3079Cq L3079Wq

def L3079W : Fin 6 → PInt := rad2W L3079Cert

theorem L3079W_le : ∀ i, (L3079Cert.wq i).toQ ≤ (L3079W i).toQ := rad2W_le _

theorem L3079W_nonneg : ∀ i, 0 ≤ (L3079Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3079Wq i).toQ := by fin_cases i <;> norm_num [L3079Wq, QR.toQ]
  exact h

theorem L3079Shape : L3079Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3079Hlo : ∀ i, ((L3079Lo i).toQ : ℝ) ≤ ((L3079Cq i).toQ : ℝ) := by
  intro i
  have h : (L3079Lo i).toQ ≤ (L3079Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3079Hhi : ∀ i, ((L3079Cq i).toQ : ℝ) ≤ ((L3079Hi i).toQ : ℝ) := by
  intro i
  have h : (L3079Cq i).toQ ≤ (L3079Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3079Hwlo : ∀ i, ((L3079Cq i).toQ : ℝ) - ((L3079Lo i).toQ : ℝ) ≤ ((L3079Wq i).toQ : ℝ) := by
  intro i
  have h : (L3079Cq i).toQ - (L3079Lo i).toQ ≤ (L3079Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3079Hwhi : ∀ i, ((L3079Hi i).toQ : ℝ) - ((L3079Cq i).toQ : ℝ) ≤ ((L3079Wq i).toQ : ℝ) := by
  intro i
  have h : (L3079Hi i).toQ - (L3079Cq i).toQ ≤ (L3079Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3079Ctx : NLCtx L3079Cert :=
  mkCtx L3079Cert L3079Hlo L3079Hhi L3079Hwlo L3079Hwhi

/-- **The packed terminal accepts `L3079`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3079Term : pCheckTerm L3079W L3079Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3079TermPos : ∀ x ∈ L3079Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3079Ctx) L3079W_le L3079W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3079Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3079Shape pshapes_len)
    L3079Shape hpos hfoldPS L3079Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3079Bank {x : Fin 6 → ℝ} (hx : x ∈ L3079Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3079TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3080 -/

def L3080Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3080Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3080Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3080Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3080Cert : NLICert6 := mkRad2Cert L3080Lo L3080Hi L3080Cq L3080Wq

def L3080W : Fin 6 → PInt := rad2W L3080Cert

theorem L3080W_le : ∀ i, (L3080Cert.wq i).toQ ≤ (L3080W i).toQ := rad2W_le _

theorem L3080W_nonneg : ∀ i, 0 ≤ (L3080Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3080Wq i).toQ := by fin_cases i <;> norm_num [L3080Wq, QR.toQ]
  exact h

theorem L3080Shape : L3080Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3080Hlo : ∀ i, ((L3080Lo i).toQ : ℝ) ≤ ((L3080Cq i).toQ : ℝ) := by
  intro i
  have h : (L3080Lo i).toQ ≤ (L3080Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3080Hhi : ∀ i, ((L3080Cq i).toQ : ℝ) ≤ ((L3080Hi i).toQ : ℝ) := by
  intro i
  have h : (L3080Cq i).toQ ≤ (L3080Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3080Hwlo : ∀ i, ((L3080Cq i).toQ : ℝ) - ((L3080Lo i).toQ : ℝ) ≤ ((L3080Wq i).toQ : ℝ) := by
  intro i
  have h : (L3080Cq i).toQ - (L3080Lo i).toQ ≤ (L3080Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3080Hwhi : ∀ i, ((L3080Hi i).toQ : ℝ) - ((L3080Cq i).toQ : ℝ) ≤ ((L3080Wq i).toQ : ℝ) := by
  intro i
  have h : (L3080Hi i).toQ - (L3080Cq i).toQ ≤ (L3080Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3080Ctx : NLCtx L3080Cert :=
  mkCtx L3080Cert L3080Hlo L3080Hhi L3080Hwlo L3080Hwhi

/-- **The packed terminal accepts `L3080`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3080Term : pCheckTerm L3080W L3080Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3080TermPos : ∀ x ∈ L3080Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3080Ctx) L3080W_le L3080W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3080Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3080Shape pshapes_len)
    L3080Shape hpos hfoldPS L3080Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3080Bank {x : Fin 6 → ℝ} (hx : x ∈ L3080Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3080TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3081 -/

def L3081Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3081Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3081Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3081Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3081Cert : NLICert6 := mkRad2Cert L3081Lo L3081Hi L3081Cq L3081Wq

def L3081W : Fin 6 → PInt := rad2W L3081Cert

theorem L3081W_le : ∀ i, (L3081Cert.wq i).toQ ≤ (L3081W i).toQ := rad2W_le _

theorem L3081W_nonneg : ∀ i, 0 ≤ (L3081Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3081Wq i).toQ := by fin_cases i <;> norm_num [L3081Wq, QR.toQ]
  exact h

theorem L3081Shape : L3081Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3081Hlo : ∀ i, ((L3081Lo i).toQ : ℝ) ≤ ((L3081Cq i).toQ : ℝ) := by
  intro i
  have h : (L3081Lo i).toQ ≤ (L3081Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3081Hhi : ∀ i, ((L3081Cq i).toQ : ℝ) ≤ ((L3081Hi i).toQ : ℝ) := by
  intro i
  have h : (L3081Cq i).toQ ≤ (L3081Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3081Hwlo : ∀ i, ((L3081Cq i).toQ : ℝ) - ((L3081Lo i).toQ : ℝ) ≤ ((L3081Wq i).toQ : ℝ) := by
  intro i
  have h : (L3081Cq i).toQ - (L3081Lo i).toQ ≤ (L3081Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3081Hwhi : ∀ i, ((L3081Hi i).toQ : ℝ) - ((L3081Cq i).toQ : ℝ) ≤ ((L3081Wq i).toQ : ℝ) := by
  intro i
  have h : (L3081Hi i).toQ - (L3081Cq i).toQ ≤ (L3081Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3081Ctx : NLCtx L3081Cert :=
  mkCtx L3081Cert L3081Hlo L3081Hhi L3081Hwlo L3081Hwhi

/-- **The packed terminal accepts `L3081`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3081Term : pCheckTerm L3081W L3081Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3081TermPos : ∀ x ∈ L3081Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3081Ctx) L3081W_le L3081W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3081Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3081Shape pshapes_len)
    L3081Shape hpos hfoldPS L3081Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3081Bank {x : Fin 6 → ℝ} (hx : x ∈ L3081Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3081TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3082 -/

def L3082Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3082Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3082Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3082Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3082Cert : NLICert6 := mkRad2Cert L3082Lo L3082Hi L3082Cq L3082Wq

def L3082W : Fin 6 → PInt := rad2W L3082Cert

theorem L3082W_le : ∀ i, (L3082Cert.wq i).toQ ≤ (L3082W i).toQ := rad2W_le _

theorem L3082W_nonneg : ∀ i, 0 ≤ (L3082Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3082Wq i).toQ := by fin_cases i <;> norm_num [L3082Wq, QR.toQ]
  exact h

theorem L3082Shape : L3082Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3082Hlo : ∀ i, ((L3082Lo i).toQ : ℝ) ≤ ((L3082Cq i).toQ : ℝ) := by
  intro i
  have h : (L3082Lo i).toQ ≤ (L3082Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3082Hhi : ∀ i, ((L3082Cq i).toQ : ℝ) ≤ ((L3082Hi i).toQ : ℝ) := by
  intro i
  have h : (L3082Cq i).toQ ≤ (L3082Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3082Hwlo : ∀ i, ((L3082Cq i).toQ : ℝ) - ((L3082Lo i).toQ : ℝ) ≤ ((L3082Wq i).toQ : ℝ) := by
  intro i
  have h : (L3082Cq i).toQ - (L3082Lo i).toQ ≤ (L3082Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3082Hwhi : ∀ i, ((L3082Hi i).toQ : ℝ) - ((L3082Cq i).toQ : ℝ) ≤ ((L3082Wq i).toQ : ℝ) := by
  intro i
  have h : (L3082Hi i).toQ - (L3082Cq i).toQ ≤ (L3082Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3082Ctx : NLCtx L3082Cert :=
  mkCtx L3082Cert L3082Hlo L3082Hhi L3082Hwlo L3082Hwhi

/-- **The packed terminal accepts `L3082`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3082Term : pCheckTerm L3082W L3082Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3082TermPos : ∀ x ∈ L3082Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3082Ctx) L3082W_le L3082W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3082Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3082Shape pshapes_len)
    L3082Shape hpos hfoldPS L3082Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3082Bank {x : Fin 6 → ℝ} (hx : x ∈ L3082Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3082TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3083 -/

def L3083Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3083Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3083Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3083Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3083Cert : NLICert6 := mkRad2Cert L3083Lo L3083Hi L3083Cq L3083Wq

def L3083W : Fin 6 → PInt := rad2W L3083Cert

theorem L3083W_le : ∀ i, (L3083Cert.wq i).toQ ≤ (L3083W i).toQ := rad2W_le _

theorem L3083W_nonneg : ∀ i, 0 ≤ (L3083Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3083Wq i).toQ := by fin_cases i <;> norm_num [L3083Wq, QR.toQ]
  exact h

theorem L3083Shape : L3083Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3083Hlo : ∀ i, ((L3083Lo i).toQ : ℝ) ≤ ((L3083Cq i).toQ : ℝ) := by
  intro i
  have h : (L3083Lo i).toQ ≤ (L3083Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3083Hhi : ∀ i, ((L3083Cq i).toQ : ℝ) ≤ ((L3083Hi i).toQ : ℝ) := by
  intro i
  have h : (L3083Cq i).toQ ≤ (L3083Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3083Hwlo : ∀ i, ((L3083Cq i).toQ : ℝ) - ((L3083Lo i).toQ : ℝ) ≤ ((L3083Wq i).toQ : ℝ) := by
  intro i
  have h : (L3083Cq i).toQ - (L3083Lo i).toQ ≤ (L3083Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3083Hwhi : ∀ i, ((L3083Hi i).toQ : ℝ) - ((L3083Cq i).toQ : ℝ) ≤ ((L3083Wq i).toQ : ℝ) := by
  intro i
  have h : (L3083Hi i).toQ - (L3083Cq i).toQ ≤ (L3083Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3083Ctx : NLCtx L3083Cert :=
  mkCtx L3083Cert L3083Hlo L3083Hhi L3083Hwlo L3083Hwhi

/-- **The packed terminal accepts `L3083`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3083Term : pCheckTerm L3083W L3083Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3083TermPos : ∀ x ∈ L3083Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3083Ctx) L3083W_le L3083W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3083Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3083Shape pshapes_len)
    L3083Shape hpos hfoldPS L3083Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3083Bank {x : Fin 6 → ℝ} (hx : x ∈ L3083Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3083TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3084 -/

def L3084Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3084Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3084Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3084Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3084Cert : NLICert6 := mkRad2Cert L3084Lo L3084Hi L3084Cq L3084Wq

def L3084W : Fin 6 → PInt := rad2W L3084Cert

theorem L3084W_le : ∀ i, (L3084Cert.wq i).toQ ≤ (L3084W i).toQ := rad2W_le _

theorem L3084W_nonneg : ∀ i, 0 ≤ (L3084Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3084Wq i).toQ := by fin_cases i <;> norm_num [L3084Wq, QR.toQ]
  exact h

theorem L3084Shape : L3084Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3084Hlo : ∀ i, ((L3084Lo i).toQ : ℝ) ≤ ((L3084Cq i).toQ : ℝ) := by
  intro i
  have h : (L3084Lo i).toQ ≤ (L3084Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3084Hhi : ∀ i, ((L3084Cq i).toQ : ℝ) ≤ ((L3084Hi i).toQ : ℝ) := by
  intro i
  have h : (L3084Cq i).toQ ≤ (L3084Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3084Hwlo : ∀ i, ((L3084Cq i).toQ : ℝ) - ((L3084Lo i).toQ : ℝ) ≤ ((L3084Wq i).toQ : ℝ) := by
  intro i
  have h : (L3084Cq i).toQ - (L3084Lo i).toQ ≤ (L3084Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3084Hwhi : ∀ i, ((L3084Hi i).toQ : ℝ) - ((L3084Cq i).toQ : ℝ) ≤ ((L3084Wq i).toQ : ℝ) := by
  intro i
  have h : (L3084Hi i).toQ - (L3084Cq i).toQ ≤ (L3084Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3084Ctx : NLCtx L3084Cert :=
  mkCtx L3084Cert L3084Hlo L3084Hhi L3084Hwlo L3084Hwhi

/-- **The packed terminal accepts `L3084`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3084Term : pCheckTerm L3084W L3084Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3084TermPos : ∀ x ∈ L3084Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3084Ctx) L3084W_le L3084W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3084Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3084Shape pshapes_len)
    L3084Shape hpos hfoldPS L3084Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3084Bank {x : Fin 6 → ℝ} (hx : x ∈ L3084Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3084TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3085 -/

def L3085Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3085Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3085Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3085Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3085Cert : NLICert6 := mkRad2Cert L3085Lo L3085Hi L3085Cq L3085Wq

def L3085W : Fin 6 → PInt := rad2W L3085Cert

theorem L3085W_le : ∀ i, (L3085Cert.wq i).toQ ≤ (L3085W i).toQ := rad2W_le _

theorem L3085W_nonneg : ∀ i, 0 ≤ (L3085Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3085Wq i).toQ := by fin_cases i <;> norm_num [L3085Wq, QR.toQ]
  exact h

theorem L3085Shape : L3085Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3085Hlo : ∀ i, ((L3085Lo i).toQ : ℝ) ≤ ((L3085Cq i).toQ : ℝ) := by
  intro i
  have h : (L3085Lo i).toQ ≤ (L3085Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3085Hhi : ∀ i, ((L3085Cq i).toQ : ℝ) ≤ ((L3085Hi i).toQ : ℝ) := by
  intro i
  have h : (L3085Cq i).toQ ≤ (L3085Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3085Hwlo : ∀ i, ((L3085Cq i).toQ : ℝ) - ((L3085Lo i).toQ : ℝ) ≤ ((L3085Wq i).toQ : ℝ) := by
  intro i
  have h : (L3085Cq i).toQ - (L3085Lo i).toQ ≤ (L3085Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3085Hwhi : ∀ i, ((L3085Hi i).toQ : ℝ) - ((L3085Cq i).toQ : ℝ) ≤ ((L3085Wq i).toQ : ℝ) := by
  intro i
  have h : (L3085Hi i).toQ - (L3085Cq i).toQ ≤ (L3085Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3085Ctx : NLCtx L3085Cert :=
  mkCtx L3085Cert L3085Hlo L3085Hhi L3085Hwlo L3085Hwhi

/-- **The packed terminal accepts `L3085`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3085Term : pCheckTerm L3085W L3085Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3085TermPos : ∀ x ∈ L3085Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3085Ctx) L3085W_le L3085W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3085Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3085Shape pshapes_len)
    L3085Shape hpos hfoldPS L3085Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3085Bank {x : Fin 6 → ℝ} (hx : x ∈ L3085Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3085TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3086 -/

def L3086Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3086Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3086Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3086Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3086Cert : NLICert6 := mkRad2Cert L3086Lo L3086Hi L3086Cq L3086Wq

def L3086W : Fin 6 → PInt := rad2W L3086Cert

theorem L3086W_le : ∀ i, (L3086Cert.wq i).toQ ≤ (L3086W i).toQ := rad2W_le _

theorem L3086W_nonneg : ∀ i, 0 ≤ (L3086Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3086Wq i).toQ := by fin_cases i <;> norm_num [L3086Wq, QR.toQ]
  exact h

theorem L3086Shape : L3086Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3086Hlo : ∀ i, ((L3086Lo i).toQ : ℝ) ≤ ((L3086Cq i).toQ : ℝ) := by
  intro i
  have h : (L3086Lo i).toQ ≤ (L3086Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3086Hhi : ∀ i, ((L3086Cq i).toQ : ℝ) ≤ ((L3086Hi i).toQ : ℝ) := by
  intro i
  have h : (L3086Cq i).toQ ≤ (L3086Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3086Hwlo : ∀ i, ((L3086Cq i).toQ : ℝ) - ((L3086Lo i).toQ : ℝ) ≤ ((L3086Wq i).toQ : ℝ) := by
  intro i
  have h : (L3086Cq i).toQ - (L3086Lo i).toQ ≤ (L3086Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3086Hwhi : ∀ i, ((L3086Hi i).toQ : ℝ) - ((L3086Cq i).toQ : ℝ) ≤ ((L3086Wq i).toQ : ℝ) := by
  intro i
  have h : (L3086Hi i).toQ - (L3086Cq i).toQ ≤ (L3086Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3086Ctx : NLCtx L3086Cert :=
  mkCtx L3086Cert L3086Hlo L3086Hhi L3086Hwlo L3086Hwhi

/-- **The packed terminal accepts `L3086`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3086Term : pCheckTerm L3086W L3086Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3086TermPos : ∀ x ∈ L3086Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3086Ctx) L3086W_le L3086W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3086Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3086Shape pshapes_len)
    L3086Shape hpos hfoldPS L3086Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3086Bank {x : Fin 6 → ℝ} (hx : x ∈ L3086Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3086TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3087 -/

def L3087Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3087Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3087Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3087Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3087Cert : NLICert6 := mkRad2Cert L3087Lo L3087Hi L3087Cq L3087Wq

def L3087W : Fin 6 → PInt := rad2W L3087Cert

theorem L3087W_le : ∀ i, (L3087Cert.wq i).toQ ≤ (L3087W i).toQ := rad2W_le _

theorem L3087W_nonneg : ∀ i, 0 ≤ (L3087Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3087Wq i).toQ := by fin_cases i <;> norm_num [L3087Wq, QR.toQ]
  exact h

theorem L3087Shape : L3087Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3087Hlo : ∀ i, ((L3087Lo i).toQ : ℝ) ≤ ((L3087Cq i).toQ : ℝ) := by
  intro i
  have h : (L3087Lo i).toQ ≤ (L3087Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3087Hhi : ∀ i, ((L3087Cq i).toQ : ℝ) ≤ ((L3087Hi i).toQ : ℝ) := by
  intro i
  have h : (L3087Cq i).toQ ≤ (L3087Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3087Hwlo : ∀ i, ((L3087Cq i).toQ : ℝ) - ((L3087Lo i).toQ : ℝ) ≤ ((L3087Wq i).toQ : ℝ) := by
  intro i
  have h : (L3087Cq i).toQ - (L3087Lo i).toQ ≤ (L3087Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3087Hwhi : ∀ i, ((L3087Hi i).toQ : ℝ) - ((L3087Cq i).toQ : ℝ) ≤ ((L3087Wq i).toQ : ℝ) := by
  intro i
  have h : (L3087Hi i).toQ - (L3087Cq i).toQ ≤ (L3087Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3087Ctx : NLCtx L3087Cert :=
  mkCtx L3087Cert L3087Hlo L3087Hhi L3087Hwlo L3087Hwhi

/-- **The packed terminal accepts `L3087`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3087Term : pCheckTerm L3087W L3087Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3087TermPos : ∀ x ∈ L3087Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3087Ctx) L3087W_le L3087W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3087Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3087Shape pshapes_len)
    L3087Shape hpos hfoldPS L3087Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3087Bank {x : Fin 6 → ℝ} (hx : x ∈ L3087Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3087TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
