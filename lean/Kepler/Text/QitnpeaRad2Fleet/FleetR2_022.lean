/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_022 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0352 -/

def L0352Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0352Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0352Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0352Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0352Cert : NLICert6 := mkRad2Cert L0352Lo L0352Hi L0352Cq L0352Wq

def L0352W : Fin 6 → PInt := rad2W L0352Cert

theorem L0352W_le : ∀ i, (L0352Cert.wq i).toQ ≤ (L0352W i).toQ := rad2W_le _

theorem L0352W_nonneg : ∀ i, 0 ≤ (L0352Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0352Wq i).toQ := by fin_cases i <;> norm_num [L0352Wq, QR.toQ]
  exact h

theorem L0352Shape : L0352Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0352Hlo : ∀ i, ((L0352Lo i).toQ : ℝ) ≤ ((L0352Cq i).toQ : ℝ) := by
  intro i
  have h : (L0352Lo i).toQ ≤ (L0352Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0352Hhi : ∀ i, ((L0352Cq i).toQ : ℝ) ≤ ((L0352Hi i).toQ : ℝ) := by
  intro i
  have h : (L0352Cq i).toQ ≤ (L0352Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0352Hwlo : ∀ i, ((L0352Cq i).toQ : ℝ) - ((L0352Lo i).toQ : ℝ) ≤ ((L0352Wq i).toQ : ℝ) := by
  intro i
  have h : (L0352Cq i).toQ - (L0352Lo i).toQ ≤ (L0352Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0352Hwhi : ∀ i, ((L0352Hi i).toQ : ℝ) - ((L0352Cq i).toQ : ℝ) ≤ ((L0352Wq i).toQ : ℝ) := by
  intro i
  have h : (L0352Hi i).toQ - (L0352Cq i).toQ ≤ (L0352Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0352Ctx : NLCtx L0352Cert :=
  mkCtx L0352Cert L0352Hlo L0352Hhi L0352Hwlo L0352Hwhi

/-- **The packed terminal accepts `L0352`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0352Term : pCheckTerm L0352W L0352Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0352TermPos : ∀ x ∈ L0352Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0352Ctx) L0352W_le L0352W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0352Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0352Shape pshapes_len)
    L0352Shape hpos hfoldPS L0352Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0352Bank {x : Fin 6 → ℝ} (hx : x ∈ L0352Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0352TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0353 -/

def L0353Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0353Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0353Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0353Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0353Cert : NLICert6 := mkRad2Cert L0353Lo L0353Hi L0353Cq L0353Wq

def L0353W : Fin 6 → PInt := rad2W L0353Cert

theorem L0353W_le : ∀ i, (L0353Cert.wq i).toQ ≤ (L0353W i).toQ := rad2W_le _

theorem L0353W_nonneg : ∀ i, 0 ≤ (L0353Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0353Wq i).toQ := by fin_cases i <;> norm_num [L0353Wq, QR.toQ]
  exact h

theorem L0353Shape : L0353Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0353Hlo : ∀ i, ((L0353Lo i).toQ : ℝ) ≤ ((L0353Cq i).toQ : ℝ) := by
  intro i
  have h : (L0353Lo i).toQ ≤ (L0353Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0353Hhi : ∀ i, ((L0353Cq i).toQ : ℝ) ≤ ((L0353Hi i).toQ : ℝ) := by
  intro i
  have h : (L0353Cq i).toQ ≤ (L0353Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0353Hwlo : ∀ i, ((L0353Cq i).toQ : ℝ) - ((L0353Lo i).toQ : ℝ) ≤ ((L0353Wq i).toQ : ℝ) := by
  intro i
  have h : (L0353Cq i).toQ - (L0353Lo i).toQ ≤ (L0353Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0353Hwhi : ∀ i, ((L0353Hi i).toQ : ℝ) - ((L0353Cq i).toQ : ℝ) ≤ ((L0353Wq i).toQ : ℝ) := by
  intro i
  have h : (L0353Hi i).toQ - (L0353Cq i).toQ ≤ (L0353Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0353Ctx : NLCtx L0353Cert :=
  mkCtx L0353Cert L0353Hlo L0353Hhi L0353Hwlo L0353Hwhi

/-- **The packed terminal accepts `L0353`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0353Term : pCheckTerm L0353W L0353Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0353TermPos : ∀ x ∈ L0353Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0353Ctx) L0353W_le L0353W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0353Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0353Shape pshapes_len)
    L0353Shape hpos hfoldPS L0353Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0353Bank {x : Fin 6 → ℝ} (hx : x ∈ L0353Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0353TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0354 -/

def L0354Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0354Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0354Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0354Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0354Cert : NLICert6 := mkRad2Cert L0354Lo L0354Hi L0354Cq L0354Wq

def L0354W : Fin 6 → PInt := rad2W L0354Cert

theorem L0354W_le : ∀ i, (L0354Cert.wq i).toQ ≤ (L0354W i).toQ := rad2W_le _

theorem L0354W_nonneg : ∀ i, 0 ≤ (L0354Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0354Wq i).toQ := by fin_cases i <;> norm_num [L0354Wq, QR.toQ]
  exact h

theorem L0354Shape : L0354Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0354Hlo : ∀ i, ((L0354Lo i).toQ : ℝ) ≤ ((L0354Cq i).toQ : ℝ) := by
  intro i
  have h : (L0354Lo i).toQ ≤ (L0354Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0354Hhi : ∀ i, ((L0354Cq i).toQ : ℝ) ≤ ((L0354Hi i).toQ : ℝ) := by
  intro i
  have h : (L0354Cq i).toQ ≤ (L0354Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0354Hwlo : ∀ i, ((L0354Cq i).toQ : ℝ) - ((L0354Lo i).toQ : ℝ) ≤ ((L0354Wq i).toQ : ℝ) := by
  intro i
  have h : (L0354Cq i).toQ - (L0354Lo i).toQ ≤ (L0354Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0354Hwhi : ∀ i, ((L0354Hi i).toQ : ℝ) - ((L0354Cq i).toQ : ℝ) ≤ ((L0354Wq i).toQ : ℝ) := by
  intro i
  have h : (L0354Hi i).toQ - (L0354Cq i).toQ ≤ (L0354Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0354Ctx : NLCtx L0354Cert :=
  mkCtx L0354Cert L0354Hlo L0354Hhi L0354Hwlo L0354Hwhi

/-- **The packed terminal accepts `L0354`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0354Term : pCheckTerm L0354W L0354Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0354TermPos : ∀ x ∈ L0354Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0354Ctx) L0354W_le L0354W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0354Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0354Shape pshapes_len)
    L0354Shape hpos hfoldPS L0354Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0354Bank {x : Fin 6 → ℝ} (hx : x ∈ L0354Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0354TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0355 -/

def L0355Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0355Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0355Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0355Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0355Cert : NLICert6 := mkRad2Cert L0355Lo L0355Hi L0355Cq L0355Wq

def L0355W : Fin 6 → PInt := rad2W L0355Cert

theorem L0355W_le : ∀ i, (L0355Cert.wq i).toQ ≤ (L0355W i).toQ := rad2W_le _

theorem L0355W_nonneg : ∀ i, 0 ≤ (L0355Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0355Wq i).toQ := by fin_cases i <;> norm_num [L0355Wq, QR.toQ]
  exact h

theorem L0355Shape : L0355Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0355Hlo : ∀ i, ((L0355Lo i).toQ : ℝ) ≤ ((L0355Cq i).toQ : ℝ) := by
  intro i
  have h : (L0355Lo i).toQ ≤ (L0355Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0355Hhi : ∀ i, ((L0355Cq i).toQ : ℝ) ≤ ((L0355Hi i).toQ : ℝ) := by
  intro i
  have h : (L0355Cq i).toQ ≤ (L0355Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0355Hwlo : ∀ i, ((L0355Cq i).toQ : ℝ) - ((L0355Lo i).toQ : ℝ) ≤ ((L0355Wq i).toQ : ℝ) := by
  intro i
  have h : (L0355Cq i).toQ - (L0355Lo i).toQ ≤ (L0355Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0355Hwhi : ∀ i, ((L0355Hi i).toQ : ℝ) - ((L0355Cq i).toQ : ℝ) ≤ ((L0355Wq i).toQ : ℝ) := by
  intro i
  have h : (L0355Hi i).toQ - (L0355Cq i).toQ ≤ (L0355Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0355Ctx : NLCtx L0355Cert :=
  mkCtx L0355Cert L0355Hlo L0355Hhi L0355Hwlo L0355Hwhi

/-- **The packed terminal accepts `L0355`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0355Term : pCheckTerm L0355W L0355Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0355TermPos : ∀ x ∈ L0355Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0355Ctx) L0355W_le L0355W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0355Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0355Shape pshapes_len)
    L0355Shape hpos hfoldPS L0355Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0355Bank {x : Fin 6 → ℝ} (hx : x ∈ L0355Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0355TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0356 -/

def L0356Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0356Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0356Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0356Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0356Cert : NLICert6 := mkRad2Cert L0356Lo L0356Hi L0356Cq L0356Wq

def L0356W : Fin 6 → PInt := rad2W L0356Cert

theorem L0356W_le : ∀ i, (L0356Cert.wq i).toQ ≤ (L0356W i).toQ := rad2W_le _

theorem L0356W_nonneg : ∀ i, 0 ≤ (L0356Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0356Wq i).toQ := by fin_cases i <;> norm_num [L0356Wq, QR.toQ]
  exact h

theorem L0356Shape : L0356Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0356Hlo : ∀ i, ((L0356Lo i).toQ : ℝ) ≤ ((L0356Cq i).toQ : ℝ) := by
  intro i
  have h : (L0356Lo i).toQ ≤ (L0356Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0356Hhi : ∀ i, ((L0356Cq i).toQ : ℝ) ≤ ((L0356Hi i).toQ : ℝ) := by
  intro i
  have h : (L0356Cq i).toQ ≤ (L0356Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0356Hwlo : ∀ i, ((L0356Cq i).toQ : ℝ) - ((L0356Lo i).toQ : ℝ) ≤ ((L0356Wq i).toQ : ℝ) := by
  intro i
  have h : (L0356Cq i).toQ - (L0356Lo i).toQ ≤ (L0356Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0356Hwhi : ∀ i, ((L0356Hi i).toQ : ℝ) - ((L0356Cq i).toQ : ℝ) ≤ ((L0356Wq i).toQ : ℝ) := by
  intro i
  have h : (L0356Hi i).toQ - (L0356Cq i).toQ ≤ (L0356Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0356Ctx : NLCtx L0356Cert :=
  mkCtx L0356Cert L0356Hlo L0356Hhi L0356Hwlo L0356Hwhi

/-- **The packed terminal accepts `L0356`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0356Term : pCheckTerm L0356W L0356Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0356TermPos : ∀ x ∈ L0356Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0356Ctx) L0356W_le L0356W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0356Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0356Shape pshapes_len)
    L0356Shape hpos hfoldPS L0356Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0356Bank {x : Fin 6 → ℝ} (hx : x ∈ L0356Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0356TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0357 -/

def L0357Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0357Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0357Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0357Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0357Cert : NLICert6 := mkRad2Cert L0357Lo L0357Hi L0357Cq L0357Wq

def L0357W : Fin 6 → PInt := rad2W L0357Cert

theorem L0357W_le : ∀ i, (L0357Cert.wq i).toQ ≤ (L0357W i).toQ := rad2W_le _

theorem L0357W_nonneg : ∀ i, 0 ≤ (L0357Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0357Wq i).toQ := by fin_cases i <;> norm_num [L0357Wq, QR.toQ]
  exact h

theorem L0357Shape : L0357Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0357Hlo : ∀ i, ((L0357Lo i).toQ : ℝ) ≤ ((L0357Cq i).toQ : ℝ) := by
  intro i
  have h : (L0357Lo i).toQ ≤ (L0357Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0357Hhi : ∀ i, ((L0357Cq i).toQ : ℝ) ≤ ((L0357Hi i).toQ : ℝ) := by
  intro i
  have h : (L0357Cq i).toQ ≤ (L0357Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0357Hwlo : ∀ i, ((L0357Cq i).toQ : ℝ) - ((L0357Lo i).toQ : ℝ) ≤ ((L0357Wq i).toQ : ℝ) := by
  intro i
  have h : (L0357Cq i).toQ - (L0357Lo i).toQ ≤ (L0357Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0357Hwhi : ∀ i, ((L0357Hi i).toQ : ℝ) - ((L0357Cq i).toQ : ℝ) ≤ ((L0357Wq i).toQ : ℝ) := by
  intro i
  have h : (L0357Hi i).toQ - (L0357Cq i).toQ ≤ (L0357Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0357Ctx : NLCtx L0357Cert :=
  mkCtx L0357Cert L0357Hlo L0357Hhi L0357Hwlo L0357Hwhi

/-- **The packed terminal accepts `L0357`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0357Term : pCheckTerm L0357W L0357Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0357TermPos : ∀ x ∈ L0357Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0357Ctx) L0357W_le L0357W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0357Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0357Shape pshapes_len)
    L0357Shape hpos hfoldPS L0357Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0357Bank {x : Fin 6 → ℝ} (hx : x ∈ L0357Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0357TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0358 -/

def L0358Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0358Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0358Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0358Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0358Cert : NLICert6 := mkRad2Cert L0358Lo L0358Hi L0358Cq L0358Wq

def L0358W : Fin 6 → PInt := rad2W L0358Cert

theorem L0358W_le : ∀ i, (L0358Cert.wq i).toQ ≤ (L0358W i).toQ := rad2W_le _

theorem L0358W_nonneg : ∀ i, 0 ≤ (L0358Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0358Wq i).toQ := by fin_cases i <;> norm_num [L0358Wq, QR.toQ]
  exact h

theorem L0358Shape : L0358Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0358Hlo : ∀ i, ((L0358Lo i).toQ : ℝ) ≤ ((L0358Cq i).toQ : ℝ) := by
  intro i
  have h : (L0358Lo i).toQ ≤ (L0358Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0358Hhi : ∀ i, ((L0358Cq i).toQ : ℝ) ≤ ((L0358Hi i).toQ : ℝ) := by
  intro i
  have h : (L0358Cq i).toQ ≤ (L0358Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0358Hwlo : ∀ i, ((L0358Cq i).toQ : ℝ) - ((L0358Lo i).toQ : ℝ) ≤ ((L0358Wq i).toQ : ℝ) := by
  intro i
  have h : (L0358Cq i).toQ - (L0358Lo i).toQ ≤ (L0358Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0358Hwhi : ∀ i, ((L0358Hi i).toQ : ℝ) - ((L0358Cq i).toQ : ℝ) ≤ ((L0358Wq i).toQ : ℝ) := by
  intro i
  have h : (L0358Hi i).toQ - (L0358Cq i).toQ ≤ (L0358Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0358Ctx : NLCtx L0358Cert :=
  mkCtx L0358Cert L0358Hlo L0358Hhi L0358Hwlo L0358Hwhi

/-- **The packed terminal accepts `L0358`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0358Term : pCheckTerm L0358W L0358Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0358TermPos : ∀ x ∈ L0358Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0358Ctx) L0358W_le L0358W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0358Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0358Shape pshapes_len)
    L0358Shape hpos hfoldPS L0358Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0358Bank {x : Fin 6 → ℝ} (hx : x ∈ L0358Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0358TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0359 -/

def L0359Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0359Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0359Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0359Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0359Cert : NLICert6 := mkRad2Cert L0359Lo L0359Hi L0359Cq L0359Wq

def L0359W : Fin 6 → PInt := rad2W L0359Cert

theorem L0359W_le : ∀ i, (L0359Cert.wq i).toQ ≤ (L0359W i).toQ := rad2W_le _

theorem L0359W_nonneg : ∀ i, 0 ≤ (L0359Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0359Wq i).toQ := by fin_cases i <;> norm_num [L0359Wq, QR.toQ]
  exact h

theorem L0359Shape : L0359Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0359Hlo : ∀ i, ((L0359Lo i).toQ : ℝ) ≤ ((L0359Cq i).toQ : ℝ) := by
  intro i
  have h : (L0359Lo i).toQ ≤ (L0359Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0359Hhi : ∀ i, ((L0359Cq i).toQ : ℝ) ≤ ((L0359Hi i).toQ : ℝ) := by
  intro i
  have h : (L0359Cq i).toQ ≤ (L0359Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0359Hwlo : ∀ i, ((L0359Cq i).toQ : ℝ) - ((L0359Lo i).toQ : ℝ) ≤ ((L0359Wq i).toQ : ℝ) := by
  intro i
  have h : (L0359Cq i).toQ - (L0359Lo i).toQ ≤ (L0359Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0359Hwhi : ∀ i, ((L0359Hi i).toQ : ℝ) - ((L0359Cq i).toQ : ℝ) ≤ ((L0359Wq i).toQ : ℝ) := by
  intro i
  have h : (L0359Hi i).toQ - (L0359Cq i).toQ ≤ (L0359Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0359Ctx : NLCtx L0359Cert :=
  mkCtx L0359Cert L0359Hlo L0359Hhi L0359Hwlo L0359Hwhi

/-- **The packed terminal accepts `L0359`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0359Term : pCheckTerm L0359W L0359Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0359TermPos : ∀ x ∈ L0359Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0359Ctx) L0359W_le L0359W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0359Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0359Shape pshapes_len)
    L0359Shape hpos hfoldPS L0359Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0359Bank {x : Fin 6 → ℝ} (hx : x ∈ L0359Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0359TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0360 -/

def L0360Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0360Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0360Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0360Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0360Cert : NLICert6 := mkRad2Cert L0360Lo L0360Hi L0360Cq L0360Wq

def L0360W : Fin 6 → PInt := rad2W L0360Cert

theorem L0360W_le : ∀ i, (L0360Cert.wq i).toQ ≤ (L0360W i).toQ := rad2W_le _

theorem L0360W_nonneg : ∀ i, 0 ≤ (L0360Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0360Wq i).toQ := by fin_cases i <;> norm_num [L0360Wq, QR.toQ]
  exact h

theorem L0360Shape : L0360Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0360Hlo : ∀ i, ((L0360Lo i).toQ : ℝ) ≤ ((L0360Cq i).toQ : ℝ) := by
  intro i
  have h : (L0360Lo i).toQ ≤ (L0360Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0360Hhi : ∀ i, ((L0360Cq i).toQ : ℝ) ≤ ((L0360Hi i).toQ : ℝ) := by
  intro i
  have h : (L0360Cq i).toQ ≤ (L0360Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0360Hwlo : ∀ i, ((L0360Cq i).toQ : ℝ) - ((L0360Lo i).toQ : ℝ) ≤ ((L0360Wq i).toQ : ℝ) := by
  intro i
  have h : (L0360Cq i).toQ - (L0360Lo i).toQ ≤ (L0360Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0360Hwhi : ∀ i, ((L0360Hi i).toQ : ℝ) - ((L0360Cq i).toQ : ℝ) ≤ ((L0360Wq i).toQ : ℝ) := by
  intro i
  have h : (L0360Hi i).toQ - (L0360Cq i).toQ ≤ (L0360Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0360Ctx : NLCtx L0360Cert :=
  mkCtx L0360Cert L0360Hlo L0360Hhi L0360Hwlo L0360Hwhi

/-- **The packed terminal accepts `L0360`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0360Term : pCheckTerm L0360W L0360Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0360TermPos : ∀ x ∈ L0360Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0360Ctx) L0360W_le L0360W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0360Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0360Shape pshapes_len)
    L0360Shape hpos hfoldPS L0360Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0360Bank {x : Fin 6 → ℝ} (hx : x ∈ L0360Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0360TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0361 -/

def L0361Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0361Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0361Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0361Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0361Cert : NLICert6 := mkRad2Cert L0361Lo L0361Hi L0361Cq L0361Wq

def L0361W : Fin 6 → PInt := rad2W L0361Cert

theorem L0361W_le : ∀ i, (L0361Cert.wq i).toQ ≤ (L0361W i).toQ := rad2W_le _

theorem L0361W_nonneg : ∀ i, 0 ≤ (L0361Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0361Wq i).toQ := by fin_cases i <;> norm_num [L0361Wq, QR.toQ]
  exact h

theorem L0361Shape : L0361Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0361Hlo : ∀ i, ((L0361Lo i).toQ : ℝ) ≤ ((L0361Cq i).toQ : ℝ) := by
  intro i
  have h : (L0361Lo i).toQ ≤ (L0361Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0361Hhi : ∀ i, ((L0361Cq i).toQ : ℝ) ≤ ((L0361Hi i).toQ : ℝ) := by
  intro i
  have h : (L0361Cq i).toQ ≤ (L0361Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0361Hwlo : ∀ i, ((L0361Cq i).toQ : ℝ) - ((L0361Lo i).toQ : ℝ) ≤ ((L0361Wq i).toQ : ℝ) := by
  intro i
  have h : (L0361Cq i).toQ - (L0361Lo i).toQ ≤ (L0361Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0361Hwhi : ∀ i, ((L0361Hi i).toQ : ℝ) - ((L0361Cq i).toQ : ℝ) ≤ ((L0361Wq i).toQ : ℝ) := by
  intro i
  have h : (L0361Hi i).toQ - (L0361Cq i).toQ ≤ (L0361Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0361Ctx : NLCtx L0361Cert :=
  mkCtx L0361Cert L0361Hlo L0361Hhi L0361Hwlo L0361Hwhi

/-- **The packed terminal accepts `L0361`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0361Term : pCheckTerm L0361W L0361Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0361TermPos : ∀ x ∈ L0361Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0361Ctx) L0361W_le L0361W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0361Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0361Shape pshapes_len)
    L0361Shape hpos hfoldPS L0361Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0361Bank {x : Fin 6 → ℝ} (hx : x ∈ L0361Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0361TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0362 -/

def L0362Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0362Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0362Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0362Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0362Cert : NLICert6 := mkRad2Cert L0362Lo L0362Hi L0362Cq L0362Wq

def L0362W : Fin 6 → PInt := rad2W L0362Cert

theorem L0362W_le : ∀ i, (L0362Cert.wq i).toQ ≤ (L0362W i).toQ := rad2W_le _

theorem L0362W_nonneg : ∀ i, 0 ≤ (L0362Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0362Wq i).toQ := by fin_cases i <;> norm_num [L0362Wq, QR.toQ]
  exact h

theorem L0362Shape : L0362Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0362Hlo : ∀ i, ((L0362Lo i).toQ : ℝ) ≤ ((L0362Cq i).toQ : ℝ) := by
  intro i
  have h : (L0362Lo i).toQ ≤ (L0362Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0362Hhi : ∀ i, ((L0362Cq i).toQ : ℝ) ≤ ((L0362Hi i).toQ : ℝ) := by
  intro i
  have h : (L0362Cq i).toQ ≤ (L0362Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0362Hwlo : ∀ i, ((L0362Cq i).toQ : ℝ) - ((L0362Lo i).toQ : ℝ) ≤ ((L0362Wq i).toQ : ℝ) := by
  intro i
  have h : (L0362Cq i).toQ - (L0362Lo i).toQ ≤ (L0362Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0362Hwhi : ∀ i, ((L0362Hi i).toQ : ℝ) - ((L0362Cq i).toQ : ℝ) ≤ ((L0362Wq i).toQ : ℝ) := by
  intro i
  have h : (L0362Hi i).toQ - (L0362Cq i).toQ ≤ (L0362Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0362Ctx : NLCtx L0362Cert :=
  mkCtx L0362Cert L0362Hlo L0362Hhi L0362Hwlo L0362Hwhi

/-- **The packed terminal accepts `L0362`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0362Term : pCheckTerm L0362W L0362Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0362TermPos : ∀ x ∈ L0362Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0362Ctx) L0362W_le L0362W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0362Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0362Shape pshapes_len)
    L0362Shape hpos hfoldPS L0362Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0362Bank {x : Fin 6 → ℝ} (hx : x ∈ L0362Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0362TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0363 -/

def L0363Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0363Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0363Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0363Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0363Cert : NLICert6 := mkRad2Cert L0363Lo L0363Hi L0363Cq L0363Wq

def L0363W : Fin 6 → PInt := rad2W L0363Cert

theorem L0363W_le : ∀ i, (L0363Cert.wq i).toQ ≤ (L0363W i).toQ := rad2W_le _

theorem L0363W_nonneg : ∀ i, 0 ≤ (L0363Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0363Wq i).toQ := by fin_cases i <;> norm_num [L0363Wq, QR.toQ]
  exact h

theorem L0363Shape : L0363Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0363Hlo : ∀ i, ((L0363Lo i).toQ : ℝ) ≤ ((L0363Cq i).toQ : ℝ) := by
  intro i
  have h : (L0363Lo i).toQ ≤ (L0363Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0363Hhi : ∀ i, ((L0363Cq i).toQ : ℝ) ≤ ((L0363Hi i).toQ : ℝ) := by
  intro i
  have h : (L0363Cq i).toQ ≤ (L0363Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0363Hwlo : ∀ i, ((L0363Cq i).toQ : ℝ) - ((L0363Lo i).toQ : ℝ) ≤ ((L0363Wq i).toQ : ℝ) := by
  intro i
  have h : (L0363Cq i).toQ - (L0363Lo i).toQ ≤ (L0363Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0363Hwhi : ∀ i, ((L0363Hi i).toQ : ℝ) - ((L0363Cq i).toQ : ℝ) ≤ ((L0363Wq i).toQ : ℝ) := by
  intro i
  have h : (L0363Hi i).toQ - (L0363Cq i).toQ ≤ (L0363Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0363Ctx : NLCtx L0363Cert :=
  mkCtx L0363Cert L0363Hlo L0363Hhi L0363Hwlo L0363Hwhi

/-- **The packed terminal accepts `L0363`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0363Term : pCheckTerm L0363W L0363Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0363TermPos : ∀ x ∈ L0363Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0363Ctx) L0363W_le L0363W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0363Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0363Shape pshapes_len)
    L0363Shape hpos hfoldPS L0363Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0363Bank {x : Fin 6 → ℝ} (hx : x ∈ L0363Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0363TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0364 -/

def L0364Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0364Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0364Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0364Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0364Cert : NLICert6 := mkRad2Cert L0364Lo L0364Hi L0364Cq L0364Wq

def L0364W : Fin 6 → PInt := rad2W L0364Cert

theorem L0364W_le : ∀ i, (L0364Cert.wq i).toQ ≤ (L0364W i).toQ := rad2W_le _

theorem L0364W_nonneg : ∀ i, 0 ≤ (L0364Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0364Wq i).toQ := by fin_cases i <;> norm_num [L0364Wq, QR.toQ]
  exact h

theorem L0364Shape : L0364Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0364Hlo : ∀ i, ((L0364Lo i).toQ : ℝ) ≤ ((L0364Cq i).toQ : ℝ) := by
  intro i
  have h : (L0364Lo i).toQ ≤ (L0364Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0364Hhi : ∀ i, ((L0364Cq i).toQ : ℝ) ≤ ((L0364Hi i).toQ : ℝ) := by
  intro i
  have h : (L0364Cq i).toQ ≤ (L0364Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0364Hwlo : ∀ i, ((L0364Cq i).toQ : ℝ) - ((L0364Lo i).toQ : ℝ) ≤ ((L0364Wq i).toQ : ℝ) := by
  intro i
  have h : (L0364Cq i).toQ - (L0364Lo i).toQ ≤ (L0364Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0364Hwhi : ∀ i, ((L0364Hi i).toQ : ℝ) - ((L0364Cq i).toQ : ℝ) ≤ ((L0364Wq i).toQ : ℝ) := by
  intro i
  have h : (L0364Hi i).toQ - (L0364Cq i).toQ ≤ (L0364Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0364Ctx : NLCtx L0364Cert :=
  mkCtx L0364Cert L0364Hlo L0364Hhi L0364Hwlo L0364Hwhi

/-- **The packed terminal accepts `L0364`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0364Term : pCheckTerm L0364W L0364Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0364TermPos : ∀ x ∈ L0364Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0364Ctx) L0364W_le L0364W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0364Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0364Shape pshapes_len)
    L0364Shape hpos hfoldPS L0364Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0364Bank {x : Fin 6 → ℝ} (hx : x ∈ L0364Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0364TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0365 -/

def L0365Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0365Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0365Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0365Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0365Cert : NLICert6 := mkRad2Cert L0365Lo L0365Hi L0365Cq L0365Wq

def L0365W : Fin 6 → PInt := rad2W L0365Cert

theorem L0365W_le : ∀ i, (L0365Cert.wq i).toQ ≤ (L0365W i).toQ := rad2W_le _

theorem L0365W_nonneg : ∀ i, 0 ≤ (L0365Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0365Wq i).toQ := by fin_cases i <;> norm_num [L0365Wq, QR.toQ]
  exact h

theorem L0365Shape : L0365Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0365Hlo : ∀ i, ((L0365Lo i).toQ : ℝ) ≤ ((L0365Cq i).toQ : ℝ) := by
  intro i
  have h : (L0365Lo i).toQ ≤ (L0365Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0365Hhi : ∀ i, ((L0365Cq i).toQ : ℝ) ≤ ((L0365Hi i).toQ : ℝ) := by
  intro i
  have h : (L0365Cq i).toQ ≤ (L0365Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0365Hwlo : ∀ i, ((L0365Cq i).toQ : ℝ) - ((L0365Lo i).toQ : ℝ) ≤ ((L0365Wq i).toQ : ℝ) := by
  intro i
  have h : (L0365Cq i).toQ - (L0365Lo i).toQ ≤ (L0365Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0365Hwhi : ∀ i, ((L0365Hi i).toQ : ℝ) - ((L0365Cq i).toQ : ℝ) ≤ ((L0365Wq i).toQ : ℝ) := by
  intro i
  have h : (L0365Hi i).toQ - (L0365Cq i).toQ ≤ (L0365Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0365Ctx : NLCtx L0365Cert :=
  mkCtx L0365Cert L0365Hlo L0365Hhi L0365Hwlo L0365Hwhi

/-- **The packed terminal accepts `L0365`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0365Term : pCheckTerm L0365W L0365Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0365TermPos : ∀ x ∈ L0365Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0365Ctx) L0365W_le L0365W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0365Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0365Shape pshapes_len)
    L0365Shape hpos hfoldPS L0365Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0365Bank {x : Fin 6 → ℝ} (hx : x ∈ L0365Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0365TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0366 -/

def L0366Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0366Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0366Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(82897 : Int), 39999⟩, ⟨(402897 : Int), 199999⟩]
def L0366Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0366Cert : NLICert6 := mkRad2Cert L0366Lo L0366Hi L0366Cq L0366Wq

def L0366W : Fin 6 → PInt := rad2W L0366Cert

theorem L0366W_le : ∀ i, (L0366Cert.wq i).toQ ≤ (L0366W i).toQ := rad2W_le _

theorem L0366W_nonneg : ∀ i, 0 ≤ (L0366Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0366Wq i).toQ := by fin_cases i <;> norm_num [L0366Wq, QR.toQ]
  exact h

theorem L0366Shape : L0366Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0366Hlo : ∀ i, ((L0366Lo i).toQ : ℝ) ≤ ((L0366Cq i).toQ : ℝ) := by
  intro i
  have h : (L0366Lo i).toQ ≤ (L0366Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0366Hhi : ∀ i, ((L0366Cq i).toQ : ℝ) ≤ ((L0366Hi i).toQ : ℝ) := by
  intro i
  have h : (L0366Cq i).toQ ≤ (L0366Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0366Hwlo : ∀ i, ((L0366Cq i).toQ : ℝ) - ((L0366Lo i).toQ : ℝ) ≤ ((L0366Wq i).toQ : ℝ) := by
  intro i
  have h : (L0366Cq i).toQ - (L0366Lo i).toQ ≤ (L0366Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0366Hwhi : ∀ i, ((L0366Hi i).toQ : ℝ) - ((L0366Cq i).toQ : ℝ) ≤ ((L0366Wq i).toQ : ℝ) := by
  intro i
  have h : (L0366Hi i).toQ - (L0366Cq i).toQ ≤ (L0366Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0366Ctx : NLCtx L0366Cert :=
  mkCtx L0366Cert L0366Hlo L0366Hhi L0366Hwlo L0366Hwhi

/-- **The packed terminal accepts `L0366`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0366Term : pCheckTerm L0366W L0366Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0366TermPos : ∀ x ∈ L0366Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0366Ctx) L0366W_le L0366W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0366Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0366Shape pshapes_len)
    L0366Shape hpos hfoldPS L0366Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0366Bank {x : Fin 6 → ℝ} (hx : x ∈ L0366Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0366TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0367 -/

def L0367Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(208691 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0367Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0367Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(420279 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0367Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0367Cert : NLICert6 := mkRad2Cert L0367Lo L0367Hi L0367Cq L0367Wq

def L0367W : Fin 6 → PInt := rad2W L0367Cert

theorem L0367W_le : ∀ i, (L0367Cert.wq i).toQ ≤ (L0367W i).toQ := rad2W_le _

theorem L0367W_nonneg : ∀ i, 0 ≤ (L0367Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0367Wq i).toQ := by fin_cases i <;> norm_num [L0367Wq, QR.toQ]
  exact h

theorem L0367Shape : L0367Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0367Hlo : ∀ i, ((L0367Lo i).toQ : ℝ) ≤ ((L0367Cq i).toQ : ℝ) := by
  intro i
  have h : (L0367Lo i).toQ ≤ (L0367Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0367Hhi : ∀ i, ((L0367Cq i).toQ : ℝ) ≤ ((L0367Hi i).toQ : ℝ) := by
  intro i
  have h : (L0367Cq i).toQ ≤ (L0367Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0367Hwlo : ∀ i, ((L0367Cq i).toQ : ℝ) - ((L0367Lo i).toQ : ℝ) ≤ ((L0367Wq i).toQ : ℝ) := by
  intro i
  have h : (L0367Cq i).toQ - (L0367Lo i).toQ ≤ (L0367Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0367Hwhi : ∀ i, ((L0367Hi i).toQ : ℝ) - ((L0367Cq i).toQ : ℝ) ≤ ((L0367Wq i).toQ : ℝ) := by
  intro i
  have h : (L0367Hi i).toQ - (L0367Cq i).toQ ≤ (L0367Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0367Ctx : NLCtx L0367Cert :=
  mkCtx L0367Cert L0367Hlo L0367Hhi L0367Hwlo L0367Hwhi

/-- **The packed terminal accepts `L0367`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0367Term : pCheckTerm L0367W L0367Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0367TermPos : ∀ x ∈ L0367Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0367Ctx) L0367W_le L0367W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0367Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0367Shape pshapes_len)
    L0367Shape hpos hfoldPS L0367Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0367Bank {x : Fin 6 → ℝ} (hx : x ∈ L0367Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0367TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
