/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_054 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0864 -/

def L0864Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0864Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0864Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0864Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0864Cert : NLICert6 := mkRad2Cert L0864Lo L0864Hi L0864Cq L0864Wq

def L0864W : Fin 6 → PInt := rad2W L0864Cert

theorem L0864W_le : ∀ i, (L0864Cert.wq i).toQ ≤ (L0864W i).toQ := rad2W_le _

theorem L0864W_nonneg : ∀ i, 0 ≤ (L0864Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0864Wq i).toQ := by fin_cases i <;> norm_num [L0864Wq, QR.toQ]
  exact h

theorem L0864Shape : L0864Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0864Hlo : ∀ i, ((L0864Lo i).toQ : ℝ) ≤ ((L0864Cq i).toQ : ℝ) := by
  intro i
  have h : (L0864Lo i).toQ ≤ (L0864Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0864Hhi : ∀ i, ((L0864Cq i).toQ : ℝ) ≤ ((L0864Hi i).toQ : ℝ) := by
  intro i
  have h : (L0864Cq i).toQ ≤ (L0864Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0864Hwlo : ∀ i, ((L0864Cq i).toQ : ℝ) - ((L0864Lo i).toQ : ℝ) ≤ ((L0864Wq i).toQ : ℝ) := by
  intro i
  have h : (L0864Cq i).toQ - (L0864Lo i).toQ ≤ (L0864Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0864Hwhi : ∀ i, ((L0864Hi i).toQ : ℝ) - ((L0864Cq i).toQ : ℝ) ≤ ((L0864Wq i).toQ : ℝ) := by
  intro i
  have h : (L0864Hi i).toQ - (L0864Cq i).toQ ≤ (L0864Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0864Ctx : NLCtx L0864Cert :=
  mkCtx L0864Cert L0864Hlo L0864Hhi L0864Hwlo L0864Hwhi

/-- **The packed terminal accepts `L0864`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0864Term : pCheckTerm L0864W L0864Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0864TermPos : ∀ x ∈ L0864Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0864Ctx) L0864W_le L0864W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0864Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0864Shape pshapes_len)
    L0864Shape hpos hfoldPS L0864Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0864Bank {x : Fin 6 → ℝ} (hx : x ∈ L0864Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0864TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0865 -/

def L0865Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0865Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0865Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0865Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0865Cert : NLICert6 := mkRad2Cert L0865Lo L0865Hi L0865Cq L0865Wq

def L0865W : Fin 6 → PInt := rad2W L0865Cert

theorem L0865W_le : ∀ i, (L0865Cert.wq i).toQ ≤ (L0865W i).toQ := rad2W_le _

theorem L0865W_nonneg : ∀ i, 0 ≤ (L0865Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0865Wq i).toQ := by fin_cases i <;> norm_num [L0865Wq, QR.toQ]
  exact h

theorem L0865Shape : L0865Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0865Hlo : ∀ i, ((L0865Lo i).toQ : ℝ) ≤ ((L0865Cq i).toQ : ℝ) := by
  intro i
  have h : (L0865Lo i).toQ ≤ (L0865Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0865Hhi : ∀ i, ((L0865Cq i).toQ : ℝ) ≤ ((L0865Hi i).toQ : ℝ) := by
  intro i
  have h : (L0865Cq i).toQ ≤ (L0865Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0865Hwlo : ∀ i, ((L0865Cq i).toQ : ℝ) - ((L0865Lo i).toQ : ℝ) ≤ ((L0865Wq i).toQ : ℝ) := by
  intro i
  have h : (L0865Cq i).toQ - (L0865Lo i).toQ ≤ (L0865Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0865Hwhi : ∀ i, ((L0865Hi i).toQ : ℝ) - ((L0865Cq i).toQ : ℝ) ≤ ((L0865Wq i).toQ : ℝ) := by
  intro i
  have h : (L0865Hi i).toQ - (L0865Cq i).toQ ≤ (L0865Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0865Ctx : NLCtx L0865Cert :=
  mkCtx L0865Cert L0865Hlo L0865Hhi L0865Hwlo L0865Hwhi

/-- **The packed terminal accepts `L0865`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0865Term : pCheckTerm L0865W L0865Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0865TermPos : ∀ x ∈ L0865Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0865Ctx) L0865W_le L0865W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0865Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0865Shape pshapes_len)
    L0865Shape hpos hfoldPS L0865Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0865Bank {x : Fin 6 → ℝ} (hx : x ∈ L0865Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0865TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0866 -/

def L0866Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0866Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0866Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0866Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0866Cert : NLICert6 := mkRad2Cert L0866Lo L0866Hi L0866Cq L0866Wq

def L0866W : Fin 6 → PInt := rad2W L0866Cert

theorem L0866W_le : ∀ i, (L0866Cert.wq i).toQ ≤ (L0866W i).toQ := rad2W_le _

theorem L0866W_nonneg : ∀ i, 0 ≤ (L0866Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0866Wq i).toQ := by fin_cases i <;> norm_num [L0866Wq, QR.toQ]
  exact h

theorem L0866Shape : L0866Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0866Hlo : ∀ i, ((L0866Lo i).toQ : ℝ) ≤ ((L0866Cq i).toQ : ℝ) := by
  intro i
  have h : (L0866Lo i).toQ ≤ (L0866Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0866Hhi : ∀ i, ((L0866Cq i).toQ : ℝ) ≤ ((L0866Hi i).toQ : ℝ) := by
  intro i
  have h : (L0866Cq i).toQ ≤ (L0866Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0866Hwlo : ∀ i, ((L0866Cq i).toQ : ℝ) - ((L0866Lo i).toQ : ℝ) ≤ ((L0866Wq i).toQ : ℝ) := by
  intro i
  have h : (L0866Cq i).toQ - (L0866Lo i).toQ ≤ (L0866Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0866Hwhi : ∀ i, ((L0866Hi i).toQ : ℝ) - ((L0866Cq i).toQ : ℝ) ≤ ((L0866Wq i).toQ : ℝ) := by
  intro i
  have h : (L0866Hi i).toQ - (L0866Cq i).toQ ≤ (L0866Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0866Ctx : NLCtx L0866Cert :=
  mkCtx L0866Cert L0866Hlo L0866Hhi L0866Hwlo L0866Hwhi

/-- **The packed terminal accepts `L0866`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0866Term : pCheckTerm L0866W L0866Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0866TermPos : ∀ x ∈ L0866Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0866Ctx) L0866W_le L0866W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0866Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0866Shape pshapes_len)
    L0866Shape hpos hfoldPS L0866Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0866Bank {x : Fin 6 → ℝ} (hx : x ∈ L0866Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0866TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0867 -/

def L0867Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0867Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0867Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0867Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0867Cert : NLICert6 := mkRad2Cert L0867Lo L0867Hi L0867Cq L0867Wq

def L0867W : Fin 6 → PInt := rad2W L0867Cert

theorem L0867W_le : ∀ i, (L0867Cert.wq i).toQ ≤ (L0867W i).toQ := rad2W_le _

theorem L0867W_nonneg : ∀ i, 0 ≤ (L0867Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0867Wq i).toQ := by fin_cases i <;> norm_num [L0867Wq, QR.toQ]
  exact h

theorem L0867Shape : L0867Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0867Hlo : ∀ i, ((L0867Lo i).toQ : ℝ) ≤ ((L0867Cq i).toQ : ℝ) := by
  intro i
  have h : (L0867Lo i).toQ ≤ (L0867Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0867Hhi : ∀ i, ((L0867Cq i).toQ : ℝ) ≤ ((L0867Hi i).toQ : ℝ) := by
  intro i
  have h : (L0867Cq i).toQ ≤ (L0867Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0867Hwlo : ∀ i, ((L0867Cq i).toQ : ℝ) - ((L0867Lo i).toQ : ℝ) ≤ ((L0867Wq i).toQ : ℝ) := by
  intro i
  have h : (L0867Cq i).toQ - (L0867Lo i).toQ ≤ (L0867Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0867Hwhi : ∀ i, ((L0867Hi i).toQ : ℝ) - ((L0867Cq i).toQ : ℝ) ≤ ((L0867Wq i).toQ : ℝ) := by
  intro i
  have h : (L0867Hi i).toQ - (L0867Cq i).toQ ≤ (L0867Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0867Ctx : NLCtx L0867Cert :=
  mkCtx L0867Cert L0867Hlo L0867Hhi L0867Hwlo L0867Hwhi

/-- **The packed terminal accepts `L0867`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0867Term : pCheckTerm L0867W L0867Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0867TermPos : ∀ x ∈ L0867Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0867Ctx) L0867W_le L0867W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0867Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0867Shape pshapes_len)
    L0867Shape hpos hfoldPS L0867Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0867Bank {x : Fin 6 → ℝ} (hx : x ∈ L0867Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0867TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0868 -/

def L0868Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0868Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0868Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0868Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0868Cert : NLICert6 := mkRad2Cert L0868Lo L0868Hi L0868Cq L0868Wq

def L0868W : Fin 6 → PInt := rad2W L0868Cert

theorem L0868W_le : ∀ i, (L0868Cert.wq i).toQ ≤ (L0868W i).toQ := rad2W_le _

theorem L0868W_nonneg : ∀ i, 0 ≤ (L0868Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0868Wq i).toQ := by fin_cases i <;> norm_num [L0868Wq, QR.toQ]
  exact h

theorem L0868Shape : L0868Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0868Hlo : ∀ i, ((L0868Lo i).toQ : ℝ) ≤ ((L0868Cq i).toQ : ℝ) := by
  intro i
  have h : (L0868Lo i).toQ ≤ (L0868Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0868Hhi : ∀ i, ((L0868Cq i).toQ : ℝ) ≤ ((L0868Hi i).toQ : ℝ) := by
  intro i
  have h : (L0868Cq i).toQ ≤ (L0868Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0868Hwlo : ∀ i, ((L0868Cq i).toQ : ℝ) - ((L0868Lo i).toQ : ℝ) ≤ ((L0868Wq i).toQ : ℝ) := by
  intro i
  have h : (L0868Cq i).toQ - (L0868Lo i).toQ ≤ (L0868Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0868Hwhi : ∀ i, ((L0868Hi i).toQ : ℝ) - ((L0868Cq i).toQ : ℝ) ≤ ((L0868Wq i).toQ : ℝ) := by
  intro i
  have h : (L0868Hi i).toQ - (L0868Cq i).toQ ≤ (L0868Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0868Ctx : NLCtx L0868Cert :=
  mkCtx L0868Cert L0868Hlo L0868Hhi L0868Hwlo L0868Hwhi

/-- **The packed terminal accepts `L0868`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0868Term : pCheckTerm L0868W L0868Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0868TermPos : ∀ x ∈ L0868Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0868Ctx) L0868W_le L0868W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0868Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0868Shape pshapes_len)
    L0868Shape hpos hfoldPS L0868Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0868Bank {x : Fin 6 → ℝ} (hx : x ∈ L0868Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0868TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0869 -/

def L0869Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0869Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0869Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0869Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0869Cert : NLICert6 := mkRad2Cert L0869Lo L0869Hi L0869Cq L0869Wq

def L0869W : Fin 6 → PInt := rad2W L0869Cert

theorem L0869W_le : ∀ i, (L0869Cert.wq i).toQ ≤ (L0869W i).toQ := rad2W_le _

theorem L0869W_nonneg : ∀ i, 0 ≤ (L0869Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0869Wq i).toQ := by fin_cases i <;> norm_num [L0869Wq, QR.toQ]
  exact h

theorem L0869Shape : L0869Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0869Hlo : ∀ i, ((L0869Lo i).toQ : ℝ) ≤ ((L0869Cq i).toQ : ℝ) := by
  intro i
  have h : (L0869Lo i).toQ ≤ (L0869Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0869Hhi : ∀ i, ((L0869Cq i).toQ : ℝ) ≤ ((L0869Hi i).toQ : ℝ) := by
  intro i
  have h : (L0869Cq i).toQ ≤ (L0869Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0869Hwlo : ∀ i, ((L0869Cq i).toQ : ℝ) - ((L0869Lo i).toQ : ℝ) ≤ ((L0869Wq i).toQ : ℝ) := by
  intro i
  have h : (L0869Cq i).toQ - (L0869Lo i).toQ ≤ (L0869Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0869Hwhi : ∀ i, ((L0869Hi i).toQ : ℝ) - ((L0869Cq i).toQ : ℝ) ≤ ((L0869Wq i).toQ : ℝ) := by
  intro i
  have h : (L0869Hi i).toQ - (L0869Cq i).toQ ≤ (L0869Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0869Ctx : NLCtx L0869Cert :=
  mkCtx L0869Cert L0869Hlo L0869Hhi L0869Hwlo L0869Hwhi

/-- **The packed terminal accepts `L0869`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0869Term : pCheckTerm L0869W L0869Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0869TermPos : ∀ x ∈ L0869Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0869Ctx) L0869W_le L0869W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0869Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0869Shape pshapes_len)
    L0869Shape hpos hfoldPS L0869Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0869Bank {x : Fin 6 → ℝ} (hx : x ∈ L0869Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0869TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0870 -/

def L0870Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0870Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0870Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0870Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0870Cert : NLICert6 := mkRad2Cert L0870Lo L0870Hi L0870Cq L0870Wq

def L0870W : Fin 6 → PInt := rad2W L0870Cert

theorem L0870W_le : ∀ i, (L0870Cert.wq i).toQ ≤ (L0870W i).toQ := rad2W_le _

theorem L0870W_nonneg : ∀ i, 0 ≤ (L0870Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0870Wq i).toQ := by fin_cases i <;> norm_num [L0870Wq, QR.toQ]
  exact h

theorem L0870Shape : L0870Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0870Hlo : ∀ i, ((L0870Lo i).toQ : ℝ) ≤ ((L0870Cq i).toQ : ℝ) := by
  intro i
  have h : (L0870Lo i).toQ ≤ (L0870Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0870Hhi : ∀ i, ((L0870Cq i).toQ : ℝ) ≤ ((L0870Hi i).toQ : ℝ) := by
  intro i
  have h : (L0870Cq i).toQ ≤ (L0870Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0870Hwlo : ∀ i, ((L0870Cq i).toQ : ℝ) - ((L0870Lo i).toQ : ℝ) ≤ ((L0870Wq i).toQ : ℝ) := by
  intro i
  have h : (L0870Cq i).toQ - (L0870Lo i).toQ ≤ (L0870Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0870Hwhi : ∀ i, ((L0870Hi i).toQ : ℝ) - ((L0870Cq i).toQ : ℝ) ≤ ((L0870Wq i).toQ : ℝ) := by
  intro i
  have h : (L0870Hi i).toQ - (L0870Cq i).toQ ≤ (L0870Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0870Ctx : NLCtx L0870Cert :=
  mkCtx L0870Cert L0870Hlo L0870Hhi L0870Hwlo L0870Hwhi

/-- **The packed terminal accepts `L0870`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0870Term : pCheckTerm L0870W L0870Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0870TermPos : ∀ x ∈ L0870Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0870Ctx) L0870W_le L0870W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0870Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0870Shape pshapes_len)
    L0870Shape hpos hfoldPS L0870Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0870Bank {x : Fin 6 → ℝ} (hx : x ∈ L0870Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0870TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0871 -/

def L0871Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0871Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0871Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0871Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0871Cert : NLICert6 := mkRad2Cert L0871Lo L0871Hi L0871Cq L0871Wq

def L0871W : Fin 6 → PInt := rad2W L0871Cert

theorem L0871W_le : ∀ i, (L0871Cert.wq i).toQ ≤ (L0871W i).toQ := rad2W_le _

theorem L0871W_nonneg : ∀ i, 0 ≤ (L0871Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0871Wq i).toQ := by fin_cases i <;> norm_num [L0871Wq, QR.toQ]
  exact h

theorem L0871Shape : L0871Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0871Hlo : ∀ i, ((L0871Lo i).toQ : ℝ) ≤ ((L0871Cq i).toQ : ℝ) := by
  intro i
  have h : (L0871Lo i).toQ ≤ (L0871Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0871Hhi : ∀ i, ((L0871Cq i).toQ : ℝ) ≤ ((L0871Hi i).toQ : ℝ) := by
  intro i
  have h : (L0871Cq i).toQ ≤ (L0871Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0871Hwlo : ∀ i, ((L0871Cq i).toQ : ℝ) - ((L0871Lo i).toQ : ℝ) ≤ ((L0871Wq i).toQ : ℝ) := by
  intro i
  have h : (L0871Cq i).toQ - (L0871Lo i).toQ ≤ (L0871Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0871Hwhi : ∀ i, ((L0871Hi i).toQ : ℝ) - ((L0871Cq i).toQ : ℝ) ≤ ((L0871Wq i).toQ : ℝ) := by
  intro i
  have h : (L0871Hi i).toQ - (L0871Cq i).toQ ≤ (L0871Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0871Ctx : NLCtx L0871Cert :=
  mkCtx L0871Cert L0871Hlo L0871Hhi L0871Hwlo L0871Hwhi

/-- **The packed terminal accepts `L0871`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0871Term : pCheckTerm L0871W L0871Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0871TermPos : ∀ x ∈ L0871Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0871Ctx) L0871W_le L0871W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0871Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0871Shape pshapes_len)
    L0871Shape hpos hfoldPS L0871Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0871Bank {x : Fin 6 → ℝ} (hx : x ∈ L0871Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0871TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0872 -/

def L0872Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0872Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0872Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0872Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0872Cert : NLICert6 := mkRad2Cert L0872Lo L0872Hi L0872Cq L0872Wq

def L0872W : Fin 6 → PInt := rad2W L0872Cert

theorem L0872W_le : ∀ i, (L0872Cert.wq i).toQ ≤ (L0872W i).toQ := rad2W_le _

theorem L0872W_nonneg : ∀ i, 0 ≤ (L0872Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0872Wq i).toQ := by fin_cases i <;> norm_num [L0872Wq, QR.toQ]
  exact h

theorem L0872Shape : L0872Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0872Hlo : ∀ i, ((L0872Lo i).toQ : ℝ) ≤ ((L0872Cq i).toQ : ℝ) := by
  intro i
  have h : (L0872Lo i).toQ ≤ (L0872Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0872Hhi : ∀ i, ((L0872Cq i).toQ : ℝ) ≤ ((L0872Hi i).toQ : ℝ) := by
  intro i
  have h : (L0872Cq i).toQ ≤ (L0872Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0872Hwlo : ∀ i, ((L0872Cq i).toQ : ℝ) - ((L0872Lo i).toQ : ℝ) ≤ ((L0872Wq i).toQ : ℝ) := by
  intro i
  have h : (L0872Cq i).toQ - (L0872Lo i).toQ ≤ (L0872Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0872Hwhi : ∀ i, ((L0872Hi i).toQ : ℝ) - ((L0872Cq i).toQ : ℝ) ≤ ((L0872Wq i).toQ : ℝ) := by
  intro i
  have h : (L0872Hi i).toQ - (L0872Cq i).toQ ≤ (L0872Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0872Ctx : NLCtx L0872Cert :=
  mkCtx L0872Cert L0872Hlo L0872Hhi L0872Hwlo L0872Hwhi

/-- **The packed terminal accepts `L0872`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0872Term : pCheckTerm L0872W L0872Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0872TermPos : ∀ x ∈ L0872Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0872Ctx) L0872W_le L0872W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0872Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0872Shape pshapes_len)
    L0872Shape hpos hfoldPS L0872Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0872Bank {x : Fin 6 → ℝ} (hx : x ∈ L0872Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0872TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0873 -/

def L0873Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0873Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0873Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0873Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0873Cert : NLICert6 := mkRad2Cert L0873Lo L0873Hi L0873Cq L0873Wq

def L0873W : Fin 6 → PInt := rad2W L0873Cert

theorem L0873W_le : ∀ i, (L0873Cert.wq i).toQ ≤ (L0873W i).toQ := rad2W_le _

theorem L0873W_nonneg : ∀ i, 0 ≤ (L0873Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0873Wq i).toQ := by fin_cases i <;> norm_num [L0873Wq, QR.toQ]
  exact h

theorem L0873Shape : L0873Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0873Hlo : ∀ i, ((L0873Lo i).toQ : ℝ) ≤ ((L0873Cq i).toQ : ℝ) := by
  intro i
  have h : (L0873Lo i).toQ ≤ (L0873Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0873Hhi : ∀ i, ((L0873Cq i).toQ : ℝ) ≤ ((L0873Hi i).toQ : ℝ) := by
  intro i
  have h : (L0873Cq i).toQ ≤ (L0873Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0873Hwlo : ∀ i, ((L0873Cq i).toQ : ℝ) - ((L0873Lo i).toQ : ℝ) ≤ ((L0873Wq i).toQ : ℝ) := by
  intro i
  have h : (L0873Cq i).toQ - (L0873Lo i).toQ ≤ (L0873Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0873Hwhi : ∀ i, ((L0873Hi i).toQ : ℝ) - ((L0873Cq i).toQ : ℝ) ≤ ((L0873Wq i).toQ : ℝ) := by
  intro i
  have h : (L0873Hi i).toQ - (L0873Cq i).toQ ≤ (L0873Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0873Ctx : NLCtx L0873Cert :=
  mkCtx L0873Cert L0873Hlo L0873Hhi L0873Hwlo L0873Hwhi

/-- **The packed terminal accepts `L0873`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0873Term : pCheckTerm L0873W L0873Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0873TermPos : ∀ x ∈ L0873Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0873Ctx) L0873W_le L0873W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0873Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0873Shape pshapes_len)
    L0873Shape hpos hfoldPS L0873Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0873Bank {x : Fin 6 → ℝ} (hx : x ∈ L0873Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0873TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0874 -/

def L0874Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0874Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0874Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0874Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0874Cert : NLICert6 := mkRad2Cert L0874Lo L0874Hi L0874Cq L0874Wq

def L0874W : Fin 6 → PInt := rad2W L0874Cert

theorem L0874W_le : ∀ i, (L0874Cert.wq i).toQ ≤ (L0874W i).toQ := rad2W_le _

theorem L0874W_nonneg : ∀ i, 0 ≤ (L0874Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0874Wq i).toQ := by fin_cases i <;> norm_num [L0874Wq, QR.toQ]
  exact h

theorem L0874Shape : L0874Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0874Hlo : ∀ i, ((L0874Lo i).toQ : ℝ) ≤ ((L0874Cq i).toQ : ℝ) := by
  intro i
  have h : (L0874Lo i).toQ ≤ (L0874Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0874Hhi : ∀ i, ((L0874Cq i).toQ : ℝ) ≤ ((L0874Hi i).toQ : ℝ) := by
  intro i
  have h : (L0874Cq i).toQ ≤ (L0874Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0874Hwlo : ∀ i, ((L0874Cq i).toQ : ℝ) - ((L0874Lo i).toQ : ℝ) ≤ ((L0874Wq i).toQ : ℝ) := by
  intro i
  have h : (L0874Cq i).toQ - (L0874Lo i).toQ ≤ (L0874Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0874Hwhi : ∀ i, ((L0874Hi i).toQ : ℝ) - ((L0874Cq i).toQ : ℝ) ≤ ((L0874Wq i).toQ : ℝ) := by
  intro i
  have h : (L0874Hi i).toQ - (L0874Cq i).toQ ≤ (L0874Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0874Ctx : NLCtx L0874Cert :=
  mkCtx L0874Cert L0874Hlo L0874Hhi L0874Hwlo L0874Hwhi

/-- **The packed terminal accepts `L0874`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0874Term : pCheckTerm L0874W L0874Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0874TermPos : ∀ x ∈ L0874Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0874Ctx) L0874W_le L0874W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0874Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0874Shape pshapes_len)
    L0874Shape hpos hfoldPS L0874Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0874Bank {x : Fin 6 → ℝ} (hx : x ∈ L0874Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0874TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0875 -/

def L0875Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0875Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0875Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0875Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0875Cert : NLICert6 := mkRad2Cert L0875Lo L0875Hi L0875Cq L0875Wq

def L0875W : Fin 6 → PInt := rad2W L0875Cert

theorem L0875W_le : ∀ i, (L0875Cert.wq i).toQ ≤ (L0875W i).toQ := rad2W_le _

theorem L0875W_nonneg : ∀ i, 0 ≤ (L0875Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0875Wq i).toQ := by fin_cases i <;> norm_num [L0875Wq, QR.toQ]
  exact h

theorem L0875Shape : L0875Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0875Hlo : ∀ i, ((L0875Lo i).toQ : ℝ) ≤ ((L0875Cq i).toQ : ℝ) := by
  intro i
  have h : (L0875Lo i).toQ ≤ (L0875Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0875Hhi : ∀ i, ((L0875Cq i).toQ : ℝ) ≤ ((L0875Hi i).toQ : ℝ) := by
  intro i
  have h : (L0875Cq i).toQ ≤ (L0875Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0875Hwlo : ∀ i, ((L0875Cq i).toQ : ℝ) - ((L0875Lo i).toQ : ℝ) ≤ ((L0875Wq i).toQ : ℝ) := by
  intro i
  have h : (L0875Cq i).toQ - (L0875Lo i).toQ ≤ (L0875Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0875Hwhi : ∀ i, ((L0875Hi i).toQ : ℝ) - ((L0875Cq i).toQ : ℝ) ≤ ((L0875Wq i).toQ : ℝ) := by
  intro i
  have h : (L0875Hi i).toQ - (L0875Cq i).toQ ≤ (L0875Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0875Ctx : NLCtx L0875Cert :=
  mkCtx L0875Cert L0875Hlo L0875Hhi L0875Hwlo L0875Hwhi

/-- **The packed terminal accepts `L0875`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0875Term : pCheckTerm L0875W L0875Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0875TermPos : ∀ x ∈ L0875Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0875Ctx) L0875W_le L0875W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0875Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0875Shape pshapes_len)
    L0875Shape hpos hfoldPS L0875Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0875Bank {x : Fin 6 → ℝ} (hx : x ∈ L0875Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0875TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0876 -/

def L0876Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0876Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0876Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0876Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0876Cert : NLICert6 := mkRad2Cert L0876Lo L0876Hi L0876Cq L0876Wq

def L0876W : Fin 6 → PInt := rad2W L0876Cert

theorem L0876W_le : ∀ i, (L0876Cert.wq i).toQ ≤ (L0876W i).toQ := rad2W_le _

theorem L0876W_nonneg : ∀ i, 0 ≤ (L0876Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0876Wq i).toQ := by fin_cases i <;> norm_num [L0876Wq, QR.toQ]
  exact h

theorem L0876Shape : L0876Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0876Hlo : ∀ i, ((L0876Lo i).toQ : ℝ) ≤ ((L0876Cq i).toQ : ℝ) := by
  intro i
  have h : (L0876Lo i).toQ ≤ (L0876Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0876Hhi : ∀ i, ((L0876Cq i).toQ : ℝ) ≤ ((L0876Hi i).toQ : ℝ) := by
  intro i
  have h : (L0876Cq i).toQ ≤ (L0876Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0876Hwlo : ∀ i, ((L0876Cq i).toQ : ℝ) - ((L0876Lo i).toQ : ℝ) ≤ ((L0876Wq i).toQ : ℝ) := by
  intro i
  have h : (L0876Cq i).toQ - (L0876Lo i).toQ ≤ (L0876Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0876Hwhi : ∀ i, ((L0876Hi i).toQ : ℝ) - ((L0876Cq i).toQ : ℝ) ≤ ((L0876Wq i).toQ : ℝ) := by
  intro i
  have h : (L0876Hi i).toQ - (L0876Cq i).toQ ≤ (L0876Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0876Ctx : NLCtx L0876Cert :=
  mkCtx L0876Cert L0876Hlo L0876Hhi L0876Hwlo L0876Hwhi

/-- **The packed terminal accepts `L0876`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0876Term : pCheckTerm L0876W L0876Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0876TermPos : ∀ x ∈ L0876Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0876Ctx) L0876W_le L0876W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0876Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0876Shape pshapes_len)
    L0876Shape hpos hfoldPS L0876Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0876Bank {x : Fin 6 → ℝ} (hx : x ∈ L0876Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0876TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0877 -/

def L0877Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0877Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0877Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0877Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0877Cert : NLICert6 := mkRad2Cert L0877Lo L0877Hi L0877Cq L0877Wq

def L0877W : Fin 6 → PInt := rad2W L0877Cert

theorem L0877W_le : ∀ i, (L0877Cert.wq i).toQ ≤ (L0877W i).toQ := rad2W_le _

theorem L0877W_nonneg : ∀ i, 0 ≤ (L0877Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0877Wq i).toQ := by fin_cases i <;> norm_num [L0877Wq, QR.toQ]
  exact h

theorem L0877Shape : L0877Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0877Hlo : ∀ i, ((L0877Lo i).toQ : ℝ) ≤ ((L0877Cq i).toQ : ℝ) := by
  intro i
  have h : (L0877Lo i).toQ ≤ (L0877Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0877Hhi : ∀ i, ((L0877Cq i).toQ : ℝ) ≤ ((L0877Hi i).toQ : ℝ) := by
  intro i
  have h : (L0877Cq i).toQ ≤ (L0877Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0877Hwlo : ∀ i, ((L0877Cq i).toQ : ℝ) - ((L0877Lo i).toQ : ℝ) ≤ ((L0877Wq i).toQ : ℝ) := by
  intro i
  have h : (L0877Cq i).toQ - (L0877Lo i).toQ ≤ (L0877Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0877Hwhi : ∀ i, ((L0877Hi i).toQ : ℝ) - ((L0877Cq i).toQ : ℝ) ≤ ((L0877Wq i).toQ : ℝ) := by
  intro i
  have h : (L0877Hi i).toQ - (L0877Cq i).toQ ≤ (L0877Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0877Ctx : NLCtx L0877Cert :=
  mkCtx L0877Cert L0877Hlo L0877Hhi L0877Hwlo L0877Hwhi

/-- **The packed terminal accepts `L0877`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0877Term : pCheckTerm L0877W L0877Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0877TermPos : ∀ x ∈ L0877Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0877Ctx) L0877W_le L0877W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0877Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0877Shape pshapes_len)
    L0877Shape hpos hfoldPS L0877Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0877Bank {x : Fin 6 → ℝ} (hx : x ∈ L0877Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0877TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0878 -/

def L0878Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0878Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0878Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0878Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0878Cert : NLICert6 := mkRad2Cert L0878Lo L0878Hi L0878Cq L0878Wq

def L0878W : Fin 6 → PInt := rad2W L0878Cert

theorem L0878W_le : ∀ i, (L0878Cert.wq i).toQ ≤ (L0878W i).toQ := rad2W_le _

theorem L0878W_nonneg : ∀ i, 0 ≤ (L0878Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0878Wq i).toQ := by fin_cases i <;> norm_num [L0878Wq, QR.toQ]
  exact h

theorem L0878Shape : L0878Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0878Hlo : ∀ i, ((L0878Lo i).toQ : ℝ) ≤ ((L0878Cq i).toQ : ℝ) := by
  intro i
  have h : (L0878Lo i).toQ ≤ (L0878Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0878Hhi : ∀ i, ((L0878Cq i).toQ : ℝ) ≤ ((L0878Hi i).toQ : ℝ) := by
  intro i
  have h : (L0878Cq i).toQ ≤ (L0878Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0878Hwlo : ∀ i, ((L0878Cq i).toQ : ℝ) - ((L0878Lo i).toQ : ℝ) ≤ ((L0878Wq i).toQ : ℝ) := by
  intro i
  have h : (L0878Cq i).toQ - (L0878Lo i).toQ ≤ (L0878Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0878Hwhi : ∀ i, ((L0878Hi i).toQ : ℝ) - ((L0878Cq i).toQ : ℝ) ≤ ((L0878Wq i).toQ : ℝ) := by
  intro i
  have h : (L0878Hi i).toQ - (L0878Cq i).toQ ≤ (L0878Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0878Ctx : NLCtx L0878Cert :=
  mkCtx L0878Cert L0878Hlo L0878Hhi L0878Hwlo L0878Hwhi

/-- **The packed terminal accepts `L0878`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0878Term : pCheckTerm L0878W L0878Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0878TermPos : ∀ x ∈ L0878Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0878Ctx) L0878W_le L0878W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0878Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0878Shape pshapes_len)
    L0878Shape hpos hfoldPS L0878Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0878Bank {x : Fin 6 → ℝ} (hx : x ∈ L0878Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0878TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0879 -/

def L0879Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0879Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0879Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0879Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0879Cert : NLICert6 := mkRad2Cert L0879Lo L0879Hi L0879Cq L0879Wq

def L0879W : Fin 6 → PInt := rad2W L0879Cert

theorem L0879W_le : ∀ i, (L0879Cert.wq i).toQ ≤ (L0879W i).toQ := rad2W_le _

theorem L0879W_nonneg : ∀ i, 0 ≤ (L0879Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0879Wq i).toQ := by fin_cases i <;> norm_num [L0879Wq, QR.toQ]
  exact h

theorem L0879Shape : L0879Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0879Hlo : ∀ i, ((L0879Lo i).toQ : ℝ) ≤ ((L0879Cq i).toQ : ℝ) := by
  intro i
  have h : (L0879Lo i).toQ ≤ (L0879Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0879Hhi : ∀ i, ((L0879Cq i).toQ : ℝ) ≤ ((L0879Hi i).toQ : ℝ) := by
  intro i
  have h : (L0879Cq i).toQ ≤ (L0879Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0879Hwlo : ∀ i, ((L0879Cq i).toQ : ℝ) - ((L0879Lo i).toQ : ℝ) ≤ ((L0879Wq i).toQ : ℝ) := by
  intro i
  have h : (L0879Cq i).toQ - (L0879Lo i).toQ ≤ (L0879Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0879Hwhi : ∀ i, ((L0879Hi i).toQ : ℝ) - ((L0879Cq i).toQ : ℝ) ≤ ((L0879Wq i).toQ : ℝ) := by
  intro i
  have h : (L0879Hi i).toQ - (L0879Cq i).toQ ≤ (L0879Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0879Ctx : NLCtx L0879Cert :=
  mkCtx L0879Cert L0879Hlo L0879Hhi L0879Hwlo L0879Hwhi

/-- **The packed terminal accepts `L0879`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0879Term : pCheckTerm L0879W L0879Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0879TermPos : ∀ x ∈ L0879Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0879Ctx) L0879W_le L0879W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0879Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0879Shape pshapes_len)
    L0879Shape hpos hfoldPS L0879Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0879Bank {x : Fin 6 → ℝ} (hx : x ∈ L0879Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0879TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
