/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_179 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2864 -/

def L2864Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2864Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2864Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L2864Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2864Cert : NLICert6 := mkRad2Cert L2864Lo L2864Hi L2864Cq L2864Wq

def L2864W : Fin 6 → PInt := rad2W L2864Cert

theorem L2864W_le : ∀ i, (L2864Cert.wq i).toQ ≤ (L2864W i).toQ := rad2W_le _

theorem L2864W_nonneg : ∀ i, 0 ≤ (L2864Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2864Wq i).toQ := by fin_cases i <;> norm_num [L2864Wq, QR.toQ]
  exact h

theorem L2864Shape : L2864Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2864Hlo : ∀ i, ((L2864Lo i).toQ : ℝ) ≤ ((L2864Cq i).toQ : ℝ) := by
  intro i
  have h : (L2864Lo i).toQ ≤ (L2864Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2864Hhi : ∀ i, ((L2864Cq i).toQ : ℝ) ≤ ((L2864Hi i).toQ : ℝ) := by
  intro i
  have h : (L2864Cq i).toQ ≤ (L2864Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2864Hwlo : ∀ i, ((L2864Cq i).toQ : ℝ) - ((L2864Lo i).toQ : ℝ) ≤ ((L2864Wq i).toQ : ℝ) := by
  intro i
  have h : (L2864Cq i).toQ - (L2864Lo i).toQ ≤ (L2864Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2864Hwhi : ∀ i, ((L2864Hi i).toQ : ℝ) - ((L2864Cq i).toQ : ℝ) ≤ ((L2864Wq i).toQ : ℝ) := by
  intro i
  have h : (L2864Hi i).toQ - (L2864Cq i).toQ ≤ (L2864Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2864Ctx : NLCtx L2864Cert :=
  mkCtx L2864Cert L2864Hlo L2864Hhi L2864Hwlo L2864Hwhi

/-- **The packed terminal accepts `L2864`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2864Term : pCheckTerm L2864W L2864Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2864TermPos : ∀ x ∈ L2864Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2864Ctx) L2864W_le L2864W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2864Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2864Shape pshapes_len)
    L2864Shape hpos hfoldPS L2864Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2864Bank {x : Fin 6 → ℝ} (hx : x ∈ L2864Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2864TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2865 -/

def L2865Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2865Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2865Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩]
def L2865Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2865Cert : NLICert6 := mkRad2Cert L2865Lo L2865Hi L2865Cq L2865Wq

def L2865W : Fin 6 → PInt := rad2W L2865Cert

theorem L2865W_le : ∀ i, (L2865Cert.wq i).toQ ≤ (L2865W i).toQ := rad2W_le _

theorem L2865W_nonneg : ∀ i, 0 ≤ (L2865Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2865Wq i).toQ := by fin_cases i <;> norm_num [L2865Wq, QR.toQ]
  exact h

theorem L2865Shape : L2865Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2865Hlo : ∀ i, ((L2865Lo i).toQ : ℝ) ≤ ((L2865Cq i).toQ : ℝ) := by
  intro i
  have h : (L2865Lo i).toQ ≤ (L2865Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2865Hhi : ∀ i, ((L2865Cq i).toQ : ℝ) ≤ ((L2865Hi i).toQ : ℝ) := by
  intro i
  have h : (L2865Cq i).toQ ≤ (L2865Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2865Hwlo : ∀ i, ((L2865Cq i).toQ : ℝ) - ((L2865Lo i).toQ : ℝ) ≤ ((L2865Wq i).toQ : ℝ) := by
  intro i
  have h : (L2865Cq i).toQ - (L2865Lo i).toQ ≤ (L2865Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2865Hwhi : ∀ i, ((L2865Hi i).toQ : ℝ) - ((L2865Cq i).toQ : ℝ) ≤ ((L2865Wq i).toQ : ℝ) := by
  intro i
  have h : (L2865Hi i).toQ - (L2865Cq i).toQ ≤ (L2865Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2865Ctx : NLCtx L2865Cert :=
  mkCtx L2865Cert L2865Hlo L2865Hhi L2865Hwlo L2865Hwhi

/-- **The packed terminal accepts `L2865`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2865Term : pCheckTerm L2865W L2865Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2865TermPos : ∀ x ∈ L2865Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2865Ctx) L2865W_le L2865W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2865Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2865Shape pshapes_len)
    L2865Shape hpos hfoldPS L2865Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2865Bank {x : Fin 6 → ℝ} (hx : x ∈ L2865Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2865TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2866 -/

def L2866Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2866Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2866Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L2866Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2866Cert : NLICert6 := mkRad2Cert L2866Lo L2866Hi L2866Cq L2866Wq

def L2866W : Fin 6 → PInt := rad2W L2866Cert

theorem L2866W_le : ∀ i, (L2866Cert.wq i).toQ ≤ (L2866W i).toQ := rad2W_le _

theorem L2866W_nonneg : ∀ i, 0 ≤ (L2866Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2866Wq i).toQ := by fin_cases i <;> norm_num [L2866Wq, QR.toQ]
  exact h

theorem L2866Shape : L2866Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2866Hlo : ∀ i, ((L2866Lo i).toQ : ℝ) ≤ ((L2866Cq i).toQ : ℝ) := by
  intro i
  have h : (L2866Lo i).toQ ≤ (L2866Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2866Hhi : ∀ i, ((L2866Cq i).toQ : ℝ) ≤ ((L2866Hi i).toQ : ℝ) := by
  intro i
  have h : (L2866Cq i).toQ ≤ (L2866Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2866Hwlo : ∀ i, ((L2866Cq i).toQ : ℝ) - ((L2866Lo i).toQ : ℝ) ≤ ((L2866Wq i).toQ : ℝ) := by
  intro i
  have h : (L2866Cq i).toQ - (L2866Lo i).toQ ≤ (L2866Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2866Hwhi : ∀ i, ((L2866Hi i).toQ : ℝ) - ((L2866Cq i).toQ : ℝ) ≤ ((L2866Wq i).toQ : ℝ) := by
  intro i
  have h : (L2866Hi i).toQ - (L2866Cq i).toQ ≤ (L2866Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2866Ctx : NLCtx L2866Cert :=
  mkCtx L2866Cert L2866Hlo L2866Hhi L2866Hwlo L2866Hwhi

/-- **The packed terminal accepts `L2866`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2866Term : pCheckTerm L2866W L2866Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2866TermPos : ∀ x ∈ L2866Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2866Ctx) L2866W_le L2866W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2866Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2866Shape pshapes_len)
    L2866Shape hpos hfoldPS L2866Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2866Bank {x : Fin 6 → ℝ} (hx : x ∈ L2866Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2866TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2867 -/

def L2867Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2867Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2867Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩]
def L2867Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2867Cert : NLICert6 := mkRad2Cert L2867Lo L2867Hi L2867Cq L2867Wq

def L2867W : Fin 6 → PInt := rad2W L2867Cert

theorem L2867W_le : ∀ i, (L2867Cert.wq i).toQ ≤ (L2867W i).toQ := rad2W_le _

theorem L2867W_nonneg : ∀ i, 0 ≤ (L2867Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2867Wq i).toQ := by fin_cases i <;> norm_num [L2867Wq, QR.toQ]
  exact h

theorem L2867Shape : L2867Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2867Hlo : ∀ i, ((L2867Lo i).toQ : ℝ) ≤ ((L2867Cq i).toQ : ℝ) := by
  intro i
  have h : (L2867Lo i).toQ ≤ (L2867Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2867Hhi : ∀ i, ((L2867Cq i).toQ : ℝ) ≤ ((L2867Hi i).toQ : ℝ) := by
  intro i
  have h : (L2867Cq i).toQ ≤ (L2867Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2867Hwlo : ∀ i, ((L2867Cq i).toQ : ℝ) - ((L2867Lo i).toQ : ℝ) ≤ ((L2867Wq i).toQ : ℝ) := by
  intro i
  have h : (L2867Cq i).toQ - (L2867Lo i).toQ ≤ (L2867Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2867Hwhi : ∀ i, ((L2867Hi i).toQ : ℝ) - ((L2867Cq i).toQ : ℝ) ≤ ((L2867Wq i).toQ : ℝ) := by
  intro i
  have h : (L2867Hi i).toQ - (L2867Cq i).toQ ≤ (L2867Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2867Ctx : NLCtx L2867Cert :=
  mkCtx L2867Cert L2867Hlo L2867Hhi L2867Hwlo L2867Hwhi

/-- **The packed terminal accepts `L2867`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2867Term : pCheckTerm L2867W L2867Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2867TermPos : ∀ x ∈ L2867Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2867Ctx) L2867W_le L2867W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2867Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2867Shape pshapes_len)
    L2867Shape hpos hfoldPS L2867Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2867Bank {x : Fin 6 → ℝ} (hx : x ∈ L2867Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2867TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2868 -/

def L2868Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2868Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2868Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L2868Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2868Cert : NLICert6 := mkRad2Cert L2868Lo L2868Hi L2868Cq L2868Wq

def L2868W : Fin 6 → PInt := rad2W L2868Cert

theorem L2868W_le : ∀ i, (L2868Cert.wq i).toQ ≤ (L2868W i).toQ := rad2W_le _

theorem L2868W_nonneg : ∀ i, 0 ≤ (L2868Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2868Wq i).toQ := by fin_cases i <;> norm_num [L2868Wq, QR.toQ]
  exact h

theorem L2868Shape : L2868Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2868Hlo : ∀ i, ((L2868Lo i).toQ : ℝ) ≤ ((L2868Cq i).toQ : ℝ) := by
  intro i
  have h : (L2868Lo i).toQ ≤ (L2868Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2868Hhi : ∀ i, ((L2868Cq i).toQ : ℝ) ≤ ((L2868Hi i).toQ : ℝ) := by
  intro i
  have h : (L2868Cq i).toQ ≤ (L2868Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2868Hwlo : ∀ i, ((L2868Cq i).toQ : ℝ) - ((L2868Lo i).toQ : ℝ) ≤ ((L2868Wq i).toQ : ℝ) := by
  intro i
  have h : (L2868Cq i).toQ - (L2868Lo i).toQ ≤ (L2868Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2868Hwhi : ∀ i, ((L2868Hi i).toQ : ℝ) - ((L2868Cq i).toQ : ℝ) ≤ ((L2868Wq i).toQ : ℝ) := by
  intro i
  have h : (L2868Hi i).toQ - (L2868Cq i).toQ ≤ (L2868Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2868Ctx : NLCtx L2868Cert :=
  mkCtx L2868Cert L2868Hlo L2868Hhi L2868Hwlo L2868Hwhi

/-- **The packed terminal accepts `L2868`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2868Term : pCheckTerm L2868W L2868Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2868TermPos : ∀ x ∈ L2868Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2868Ctx) L2868W_le L2868W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2868Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2868Shape pshapes_len)
    L2868Shape hpos hfoldPS L2868Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2868Bank {x : Fin 6 → ℝ} (hx : x ∈ L2868Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2868TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2869 -/

def L2869Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2869Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2869Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩]
def L2869Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2869Cert : NLICert6 := mkRad2Cert L2869Lo L2869Hi L2869Cq L2869Wq

def L2869W : Fin 6 → PInt := rad2W L2869Cert

theorem L2869W_le : ∀ i, (L2869Cert.wq i).toQ ≤ (L2869W i).toQ := rad2W_le _

theorem L2869W_nonneg : ∀ i, 0 ≤ (L2869Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2869Wq i).toQ := by fin_cases i <;> norm_num [L2869Wq, QR.toQ]
  exact h

theorem L2869Shape : L2869Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2869Hlo : ∀ i, ((L2869Lo i).toQ : ℝ) ≤ ((L2869Cq i).toQ : ℝ) := by
  intro i
  have h : (L2869Lo i).toQ ≤ (L2869Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2869Hhi : ∀ i, ((L2869Cq i).toQ : ℝ) ≤ ((L2869Hi i).toQ : ℝ) := by
  intro i
  have h : (L2869Cq i).toQ ≤ (L2869Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2869Hwlo : ∀ i, ((L2869Cq i).toQ : ℝ) - ((L2869Lo i).toQ : ℝ) ≤ ((L2869Wq i).toQ : ℝ) := by
  intro i
  have h : (L2869Cq i).toQ - (L2869Lo i).toQ ≤ (L2869Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2869Hwhi : ∀ i, ((L2869Hi i).toQ : ℝ) - ((L2869Cq i).toQ : ℝ) ≤ ((L2869Wq i).toQ : ℝ) := by
  intro i
  have h : (L2869Hi i).toQ - (L2869Cq i).toQ ≤ (L2869Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2869Ctx : NLCtx L2869Cert :=
  mkCtx L2869Cert L2869Hlo L2869Hhi L2869Hwlo L2869Hwhi

/-- **The packed terminal accepts `L2869`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2869Term : pCheckTerm L2869W L2869Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2869TermPos : ∀ x ∈ L2869Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2869Ctx) L2869W_le L2869W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2869Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2869Shape pshapes_len)
    L2869Shape hpos hfoldPS L2869Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2869Bank {x : Fin 6 → ℝ} (hx : x ∈ L2869Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2869TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2870 -/

def L2870Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2870Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2870Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L2870Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2870Cert : NLICert6 := mkRad2Cert L2870Lo L2870Hi L2870Cq L2870Wq

def L2870W : Fin 6 → PInt := rad2W L2870Cert

theorem L2870W_le : ∀ i, (L2870Cert.wq i).toQ ≤ (L2870W i).toQ := rad2W_le _

theorem L2870W_nonneg : ∀ i, 0 ≤ (L2870Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2870Wq i).toQ := by fin_cases i <;> norm_num [L2870Wq, QR.toQ]
  exact h

theorem L2870Shape : L2870Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2870Hlo : ∀ i, ((L2870Lo i).toQ : ℝ) ≤ ((L2870Cq i).toQ : ℝ) := by
  intro i
  have h : (L2870Lo i).toQ ≤ (L2870Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2870Hhi : ∀ i, ((L2870Cq i).toQ : ℝ) ≤ ((L2870Hi i).toQ : ℝ) := by
  intro i
  have h : (L2870Cq i).toQ ≤ (L2870Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2870Hwlo : ∀ i, ((L2870Cq i).toQ : ℝ) - ((L2870Lo i).toQ : ℝ) ≤ ((L2870Wq i).toQ : ℝ) := by
  intro i
  have h : (L2870Cq i).toQ - (L2870Lo i).toQ ≤ (L2870Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2870Hwhi : ∀ i, ((L2870Hi i).toQ : ℝ) - ((L2870Cq i).toQ : ℝ) ≤ ((L2870Wq i).toQ : ℝ) := by
  intro i
  have h : (L2870Hi i).toQ - (L2870Cq i).toQ ≤ (L2870Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2870Ctx : NLCtx L2870Cert :=
  mkCtx L2870Cert L2870Hlo L2870Hhi L2870Hwlo L2870Hwhi

/-- **The packed terminal accepts `L2870`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2870Term : pCheckTerm L2870W L2870Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2870TermPos : ∀ x ∈ L2870Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2870Ctx) L2870W_le L2870W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2870Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2870Shape pshapes_len)
    L2870Shape hpos hfoldPS L2870Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2870Bank {x : Fin 6 → ℝ} (hx : x ∈ L2870Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2870TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2871 -/

def L2871Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2871Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2871Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩]
def L2871Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2871Cert : NLICert6 := mkRad2Cert L2871Lo L2871Hi L2871Cq L2871Wq

def L2871W : Fin 6 → PInt := rad2W L2871Cert

theorem L2871W_le : ∀ i, (L2871Cert.wq i).toQ ≤ (L2871W i).toQ := rad2W_le _

theorem L2871W_nonneg : ∀ i, 0 ≤ (L2871Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2871Wq i).toQ := by fin_cases i <;> norm_num [L2871Wq, QR.toQ]
  exact h

theorem L2871Shape : L2871Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2871Hlo : ∀ i, ((L2871Lo i).toQ : ℝ) ≤ ((L2871Cq i).toQ : ℝ) := by
  intro i
  have h : (L2871Lo i).toQ ≤ (L2871Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2871Hhi : ∀ i, ((L2871Cq i).toQ : ℝ) ≤ ((L2871Hi i).toQ : ℝ) := by
  intro i
  have h : (L2871Cq i).toQ ≤ (L2871Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2871Hwlo : ∀ i, ((L2871Cq i).toQ : ℝ) - ((L2871Lo i).toQ : ℝ) ≤ ((L2871Wq i).toQ : ℝ) := by
  intro i
  have h : (L2871Cq i).toQ - (L2871Lo i).toQ ≤ (L2871Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2871Hwhi : ∀ i, ((L2871Hi i).toQ : ℝ) - ((L2871Cq i).toQ : ℝ) ≤ ((L2871Wq i).toQ : ℝ) := by
  intro i
  have h : (L2871Hi i).toQ - (L2871Cq i).toQ ≤ (L2871Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2871Ctx : NLCtx L2871Cert :=
  mkCtx L2871Cert L2871Hlo L2871Hhi L2871Hwlo L2871Hwhi

/-- **The packed terminal accepts `L2871`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2871Term : pCheckTerm L2871W L2871Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2871TermPos : ∀ x ∈ L2871Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2871Ctx) L2871W_le L2871W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2871Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2871Shape pshapes_len)
    L2871Shape hpos hfoldPS L2871Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2871Bank {x : Fin 6 → ℝ} (hx : x ∈ L2871Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2871TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2872 -/

def L2872Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2872Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2872Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2872Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2872Cert : NLICert6 := mkRad2Cert L2872Lo L2872Hi L2872Cq L2872Wq

def L2872W : Fin 6 → PInt := rad2W L2872Cert

theorem L2872W_le : ∀ i, (L2872Cert.wq i).toQ ≤ (L2872W i).toQ := rad2W_le _

theorem L2872W_nonneg : ∀ i, 0 ≤ (L2872Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2872Wq i).toQ := by fin_cases i <;> norm_num [L2872Wq, QR.toQ]
  exact h

theorem L2872Shape : L2872Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2872Hlo : ∀ i, ((L2872Lo i).toQ : ℝ) ≤ ((L2872Cq i).toQ : ℝ) := by
  intro i
  have h : (L2872Lo i).toQ ≤ (L2872Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2872Hhi : ∀ i, ((L2872Cq i).toQ : ℝ) ≤ ((L2872Hi i).toQ : ℝ) := by
  intro i
  have h : (L2872Cq i).toQ ≤ (L2872Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2872Hwlo : ∀ i, ((L2872Cq i).toQ : ℝ) - ((L2872Lo i).toQ : ℝ) ≤ ((L2872Wq i).toQ : ℝ) := by
  intro i
  have h : (L2872Cq i).toQ - (L2872Lo i).toQ ≤ (L2872Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2872Hwhi : ∀ i, ((L2872Hi i).toQ : ℝ) - ((L2872Cq i).toQ : ℝ) ≤ ((L2872Wq i).toQ : ℝ) := by
  intro i
  have h : (L2872Hi i).toQ - (L2872Cq i).toQ ≤ (L2872Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2872Ctx : NLCtx L2872Cert :=
  mkCtx L2872Cert L2872Hlo L2872Hhi L2872Hwlo L2872Hwhi

/-- **The packed terminal accepts `L2872`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2872Term : pCheckTerm L2872W L2872Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2872TermPos : ∀ x ∈ L2872Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2872Ctx) L2872W_le L2872W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2872Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2872Shape pshapes_len)
    L2872Shape hpos hfoldPS L2872Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2872Bank {x : Fin 6 → ℝ} (hx : x ∈ L2872Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2872TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2873 -/

def L2873Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2873Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2873Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩]
def L2873Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2873Cert : NLICert6 := mkRad2Cert L2873Lo L2873Hi L2873Cq L2873Wq

def L2873W : Fin 6 → PInt := rad2W L2873Cert

theorem L2873W_le : ∀ i, (L2873Cert.wq i).toQ ≤ (L2873W i).toQ := rad2W_le _

theorem L2873W_nonneg : ∀ i, 0 ≤ (L2873Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2873Wq i).toQ := by fin_cases i <;> norm_num [L2873Wq, QR.toQ]
  exact h

theorem L2873Shape : L2873Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2873Hlo : ∀ i, ((L2873Lo i).toQ : ℝ) ≤ ((L2873Cq i).toQ : ℝ) := by
  intro i
  have h : (L2873Lo i).toQ ≤ (L2873Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2873Hhi : ∀ i, ((L2873Cq i).toQ : ℝ) ≤ ((L2873Hi i).toQ : ℝ) := by
  intro i
  have h : (L2873Cq i).toQ ≤ (L2873Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2873Hwlo : ∀ i, ((L2873Cq i).toQ : ℝ) - ((L2873Lo i).toQ : ℝ) ≤ ((L2873Wq i).toQ : ℝ) := by
  intro i
  have h : (L2873Cq i).toQ - (L2873Lo i).toQ ≤ (L2873Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2873Hwhi : ∀ i, ((L2873Hi i).toQ : ℝ) - ((L2873Cq i).toQ : ℝ) ≤ ((L2873Wq i).toQ : ℝ) := by
  intro i
  have h : (L2873Hi i).toQ - (L2873Cq i).toQ ≤ (L2873Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2873Ctx : NLCtx L2873Cert :=
  mkCtx L2873Cert L2873Hlo L2873Hhi L2873Hwlo L2873Hwhi

/-- **The packed terminal accepts `L2873`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2873Term : pCheckTerm L2873W L2873Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2873TermPos : ∀ x ∈ L2873Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2873Ctx) L2873W_le L2873W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2873Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2873Shape pshapes_len)
    L2873Shape hpos hfoldPS L2873Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2873Bank {x : Fin 6 → ℝ} (hx : x ∈ L2873Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2873TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2874 -/

def L2874Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2874Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2874Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2874Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2874Cert : NLICert6 := mkRad2Cert L2874Lo L2874Hi L2874Cq L2874Wq

def L2874W : Fin 6 → PInt := rad2W L2874Cert

theorem L2874W_le : ∀ i, (L2874Cert.wq i).toQ ≤ (L2874W i).toQ := rad2W_le _

theorem L2874W_nonneg : ∀ i, 0 ≤ (L2874Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2874Wq i).toQ := by fin_cases i <;> norm_num [L2874Wq, QR.toQ]
  exact h

theorem L2874Shape : L2874Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2874Hlo : ∀ i, ((L2874Lo i).toQ : ℝ) ≤ ((L2874Cq i).toQ : ℝ) := by
  intro i
  have h : (L2874Lo i).toQ ≤ (L2874Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2874Hhi : ∀ i, ((L2874Cq i).toQ : ℝ) ≤ ((L2874Hi i).toQ : ℝ) := by
  intro i
  have h : (L2874Cq i).toQ ≤ (L2874Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2874Hwlo : ∀ i, ((L2874Cq i).toQ : ℝ) - ((L2874Lo i).toQ : ℝ) ≤ ((L2874Wq i).toQ : ℝ) := by
  intro i
  have h : (L2874Cq i).toQ - (L2874Lo i).toQ ≤ (L2874Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2874Hwhi : ∀ i, ((L2874Hi i).toQ : ℝ) - ((L2874Cq i).toQ : ℝ) ≤ ((L2874Wq i).toQ : ℝ) := by
  intro i
  have h : (L2874Hi i).toQ - (L2874Cq i).toQ ≤ (L2874Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2874Ctx : NLCtx L2874Cert :=
  mkCtx L2874Cert L2874Hlo L2874Hhi L2874Hwlo L2874Hwhi

/-- **The packed terminal accepts `L2874`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2874Term : pCheckTerm L2874W L2874Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2874TermPos : ∀ x ∈ L2874Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2874Ctx) L2874W_le L2874W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2874Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2874Shape pshapes_len)
    L2874Shape hpos hfoldPS L2874Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2874Bank {x : Fin 6 → ℝ} (hx : x ∈ L2874Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2874TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2875 -/

def L2875Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2875Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2875Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2875Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L2875Cert : NLICert6 := mkRad2Cert L2875Lo L2875Hi L2875Cq L2875Wq

def L2875W : Fin 6 → PInt := rad2W L2875Cert

theorem L2875W_le : ∀ i, (L2875Cert.wq i).toQ ≤ (L2875W i).toQ := rad2W_le _

theorem L2875W_nonneg : ∀ i, 0 ≤ (L2875Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2875Wq i).toQ := by fin_cases i <;> norm_num [L2875Wq, QR.toQ]
  exact h

theorem L2875Shape : L2875Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2875Hlo : ∀ i, ((L2875Lo i).toQ : ℝ) ≤ ((L2875Cq i).toQ : ℝ) := by
  intro i
  have h : (L2875Lo i).toQ ≤ (L2875Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2875Hhi : ∀ i, ((L2875Cq i).toQ : ℝ) ≤ ((L2875Hi i).toQ : ℝ) := by
  intro i
  have h : (L2875Cq i).toQ ≤ (L2875Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2875Hwlo : ∀ i, ((L2875Cq i).toQ : ℝ) - ((L2875Lo i).toQ : ℝ) ≤ ((L2875Wq i).toQ : ℝ) := by
  intro i
  have h : (L2875Cq i).toQ - (L2875Lo i).toQ ≤ (L2875Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2875Hwhi : ∀ i, ((L2875Hi i).toQ : ℝ) - ((L2875Cq i).toQ : ℝ) ≤ ((L2875Wq i).toQ : ℝ) := by
  intro i
  have h : (L2875Hi i).toQ - (L2875Cq i).toQ ≤ (L2875Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2875Ctx : NLCtx L2875Cert :=
  mkCtx L2875Cert L2875Hlo L2875Hhi L2875Hwlo L2875Hwhi

/-- **The packed terminal accepts `L2875`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2875Term : pCheckTerm L2875W L2875Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2875TermPos : ∀ x ∈ L2875Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2875Ctx) L2875W_le L2875W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2875Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2875Shape pshapes_len)
    L2875Shape hpos hfoldPS L2875Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2875Bank {x : Fin 6 → ℝ} (hx : x ∈ L2875Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2875TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2876 -/

def L2876Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2876Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2876Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2876Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L2876Cert : NLICert6 := mkRad2Cert L2876Lo L2876Hi L2876Cq L2876Wq

def L2876W : Fin 6 → PInt := rad2W L2876Cert

theorem L2876W_le : ∀ i, (L2876Cert.wq i).toQ ≤ (L2876W i).toQ := rad2W_le _

theorem L2876W_nonneg : ∀ i, 0 ≤ (L2876Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2876Wq i).toQ := by fin_cases i <;> norm_num [L2876Wq, QR.toQ]
  exact h

theorem L2876Shape : L2876Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2876Hlo : ∀ i, ((L2876Lo i).toQ : ℝ) ≤ ((L2876Cq i).toQ : ℝ) := by
  intro i
  have h : (L2876Lo i).toQ ≤ (L2876Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2876Hhi : ∀ i, ((L2876Cq i).toQ : ℝ) ≤ ((L2876Hi i).toQ : ℝ) := by
  intro i
  have h : (L2876Cq i).toQ ≤ (L2876Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2876Hwlo : ∀ i, ((L2876Cq i).toQ : ℝ) - ((L2876Lo i).toQ : ℝ) ≤ ((L2876Wq i).toQ : ℝ) := by
  intro i
  have h : (L2876Cq i).toQ - (L2876Lo i).toQ ≤ (L2876Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2876Hwhi : ∀ i, ((L2876Hi i).toQ : ℝ) - ((L2876Cq i).toQ : ℝ) ≤ ((L2876Wq i).toQ : ℝ) := by
  intro i
  have h : (L2876Hi i).toQ - (L2876Cq i).toQ ≤ (L2876Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2876Ctx : NLCtx L2876Cert :=
  mkCtx L2876Cert L2876Hlo L2876Hhi L2876Hwlo L2876Hwhi

/-- **The packed terminal accepts `L2876`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2876Term : pCheckTerm L2876W L2876Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2876TermPos : ∀ x ∈ L2876Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2876Ctx) L2876W_le L2876W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2876Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2876Shape pshapes_len)
    L2876Shape hpos hfoldPS L2876Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2876Bank {x : Fin 6 → ℝ} (hx : x ∈ L2876Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2876TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2877 -/

def L2877Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2877Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2877Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩]
def L2877Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2877Cert : NLICert6 := mkRad2Cert L2877Lo L2877Hi L2877Cq L2877Wq

def L2877W : Fin 6 → PInt := rad2W L2877Cert

theorem L2877W_le : ∀ i, (L2877Cert.wq i).toQ ≤ (L2877W i).toQ := rad2W_le _

theorem L2877W_nonneg : ∀ i, 0 ≤ (L2877Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2877Wq i).toQ := by fin_cases i <;> norm_num [L2877Wq, QR.toQ]
  exact h

theorem L2877Shape : L2877Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2877Hlo : ∀ i, ((L2877Lo i).toQ : ℝ) ≤ ((L2877Cq i).toQ : ℝ) := by
  intro i
  have h : (L2877Lo i).toQ ≤ (L2877Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2877Hhi : ∀ i, ((L2877Cq i).toQ : ℝ) ≤ ((L2877Hi i).toQ : ℝ) := by
  intro i
  have h : (L2877Cq i).toQ ≤ (L2877Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2877Hwlo : ∀ i, ((L2877Cq i).toQ : ℝ) - ((L2877Lo i).toQ : ℝ) ≤ ((L2877Wq i).toQ : ℝ) := by
  intro i
  have h : (L2877Cq i).toQ - (L2877Lo i).toQ ≤ (L2877Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2877Hwhi : ∀ i, ((L2877Hi i).toQ : ℝ) - ((L2877Cq i).toQ : ℝ) ≤ ((L2877Wq i).toQ : ℝ) := by
  intro i
  have h : (L2877Hi i).toQ - (L2877Cq i).toQ ≤ (L2877Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2877Ctx : NLCtx L2877Cert :=
  mkCtx L2877Cert L2877Hlo L2877Hhi L2877Hwlo L2877Hwhi

/-- **The packed terminal accepts `L2877`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2877Term : pCheckTerm L2877W L2877Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2877TermPos : ∀ x ∈ L2877Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2877Ctx) L2877W_le L2877W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2877Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2877Shape pshapes_len)
    L2877Shape hpos hfoldPS L2877Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2877Bank {x : Fin 6 → ℝ} (hx : x ∈ L2877Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2877TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2878 -/

def L2878Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2878Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2878Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2878Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2878Cert : NLICert6 := mkRad2Cert L2878Lo L2878Hi L2878Cq L2878Wq

def L2878W : Fin 6 → PInt := rad2W L2878Cert

theorem L2878W_le : ∀ i, (L2878Cert.wq i).toQ ≤ (L2878W i).toQ := rad2W_le _

theorem L2878W_nonneg : ∀ i, 0 ≤ (L2878Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2878Wq i).toQ := by fin_cases i <;> norm_num [L2878Wq, QR.toQ]
  exact h

theorem L2878Shape : L2878Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2878Hlo : ∀ i, ((L2878Lo i).toQ : ℝ) ≤ ((L2878Cq i).toQ : ℝ) := by
  intro i
  have h : (L2878Lo i).toQ ≤ (L2878Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2878Hhi : ∀ i, ((L2878Cq i).toQ : ℝ) ≤ ((L2878Hi i).toQ : ℝ) := by
  intro i
  have h : (L2878Cq i).toQ ≤ (L2878Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2878Hwlo : ∀ i, ((L2878Cq i).toQ : ℝ) - ((L2878Lo i).toQ : ℝ) ≤ ((L2878Wq i).toQ : ℝ) := by
  intro i
  have h : (L2878Cq i).toQ - (L2878Lo i).toQ ≤ (L2878Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2878Hwhi : ∀ i, ((L2878Hi i).toQ : ℝ) - ((L2878Cq i).toQ : ℝ) ≤ ((L2878Wq i).toQ : ℝ) := by
  intro i
  have h : (L2878Hi i).toQ - (L2878Cq i).toQ ≤ (L2878Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2878Ctx : NLCtx L2878Cert :=
  mkCtx L2878Cert L2878Hlo L2878Hhi L2878Hwlo L2878Hwhi

/-- **The packed terminal accepts `L2878`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2878Term : pCheckTerm L2878W L2878Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2878TermPos : ∀ x ∈ L2878Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2878Ctx) L2878W_le L2878W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2878Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2878Shape pshapes_len)
    L2878Shape hpos hfoldPS L2878Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2878Bank {x : Fin 6 → ℝ} (hx : x ∈ L2878Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2878TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2879 -/

def L2879Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2879Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2879Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩]
def L2879Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2879Cert : NLICert6 := mkRad2Cert L2879Lo L2879Hi L2879Cq L2879Wq

def L2879W : Fin 6 → PInt := rad2W L2879Cert

theorem L2879W_le : ∀ i, (L2879Cert.wq i).toQ ≤ (L2879W i).toQ := rad2W_le _

theorem L2879W_nonneg : ∀ i, 0 ≤ (L2879Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2879Wq i).toQ := by fin_cases i <;> norm_num [L2879Wq, QR.toQ]
  exact h

theorem L2879Shape : L2879Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2879Hlo : ∀ i, ((L2879Lo i).toQ : ℝ) ≤ ((L2879Cq i).toQ : ℝ) := by
  intro i
  have h : (L2879Lo i).toQ ≤ (L2879Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2879Hhi : ∀ i, ((L2879Cq i).toQ : ℝ) ≤ ((L2879Hi i).toQ : ℝ) := by
  intro i
  have h : (L2879Cq i).toQ ≤ (L2879Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2879Hwlo : ∀ i, ((L2879Cq i).toQ : ℝ) - ((L2879Lo i).toQ : ℝ) ≤ ((L2879Wq i).toQ : ℝ) := by
  intro i
  have h : (L2879Cq i).toQ - (L2879Lo i).toQ ≤ (L2879Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2879Hwhi : ∀ i, ((L2879Hi i).toQ : ℝ) - ((L2879Cq i).toQ : ℝ) ≤ ((L2879Wq i).toQ : ℝ) := by
  intro i
  have h : (L2879Hi i).toQ - (L2879Cq i).toQ ≤ (L2879Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2879Ctx : NLCtx L2879Cert :=
  mkCtx L2879Cert L2879Hlo L2879Hhi L2879Hwlo L2879Hwhi

/-- **The packed terminal accepts `L2879`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2879Term : pCheckTerm L2879W L2879Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2879TermPos : ∀ x ∈ L2879Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2879Ctx) L2879W_le L2879W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2879Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2879Shape pshapes_len)
    L2879Shape hpos hfoldPS L2879Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2879Bank {x : Fin 6 → ℝ} (hx : x ∈ L2879Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2879TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
