/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_162 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2592 -/

def L2592Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2592Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2592Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2592Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2592Cert : NLICert6 := mkRad2Cert L2592Lo L2592Hi L2592Cq L2592Wq

def L2592W : Fin 6 → PInt := rad2W L2592Cert

theorem L2592W_le : ∀ i, (L2592Cert.wq i).toQ ≤ (L2592W i).toQ := rad2W_le _

theorem L2592W_nonneg : ∀ i, 0 ≤ (L2592Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2592Wq i).toQ := by fin_cases i <;> norm_num [L2592Wq, QR.toQ]
  exact h

theorem L2592Shape : L2592Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2592Hlo : ∀ i, ((L2592Lo i).toQ : ℝ) ≤ ((L2592Cq i).toQ : ℝ) := by
  intro i
  have h : (L2592Lo i).toQ ≤ (L2592Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2592Hhi : ∀ i, ((L2592Cq i).toQ : ℝ) ≤ ((L2592Hi i).toQ : ℝ) := by
  intro i
  have h : (L2592Cq i).toQ ≤ (L2592Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2592Hwlo : ∀ i, ((L2592Cq i).toQ : ℝ) - ((L2592Lo i).toQ : ℝ) ≤ ((L2592Wq i).toQ : ℝ) := by
  intro i
  have h : (L2592Cq i).toQ - (L2592Lo i).toQ ≤ (L2592Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2592Hwhi : ∀ i, ((L2592Hi i).toQ : ℝ) - ((L2592Cq i).toQ : ℝ) ≤ ((L2592Wq i).toQ : ℝ) := by
  intro i
  have h : (L2592Hi i).toQ - (L2592Cq i).toQ ≤ (L2592Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2592Ctx : NLCtx L2592Cert :=
  mkCtx L2592Cert L2592Hlo L2592Hhi L2592Hwlo L2592Hwhi

/-- **The packed terminal accepts `L2592`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2592Term : pCheckTerm L2592W L2592Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2592TermPos : ∀ x ∈ L2592Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2592Ctx) L2592W_le L2592W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2592Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2592Shape pshapes_len)
    L2592Shape hpos hfoldPS L2592Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2592Bank {x : Fin 6 → ℝ} (hx : x ∈ L2592Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2592TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2593 -/

def L2593Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2593Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2593Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2593Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2593Cert : NLICert6 := mkRad2Cert L2593Lo L2593Hi L2593Cq L2593Wq

def L2593W : Fin 6 → PInt := rad2W L2593Cert

theorem L2593W_le : ∀ i, (L2593Cert.wq i).toQ ≤ (L2593W i).toQ := rad2W_le _

theorem L2593W_nonneg : ∀ i, 0 ≤ (L2593Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2593Wq i).toQ := by fin_cases i <;> norm_num [L2593Wq, QR.toQ]
  exact h

theorem L2593Shape : L2593Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2593Hlo : ∀ i, ((L2593Lo i).toQ : ℝ) ≤ ((L2593Cq i).toQ : ℝ) := by
  intro i
  have h : (L2593Lo i).toQ ≤ (L2593Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2593Hhi : ∀ i, ((L2593Cq i).toQ : ℝ) ≤ ((L2593Hi i).toQ : ℝ) := by
  intro i
  have h : (L2593Cq i).toQ ≤ (L2593Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2593Hwlo : ∀ i, ((L2593Cq i).toQ : ℝ) - ((L2593Lo i).toQ : ℝ) ≤ ((L2593Wq i).toQ : ℝ) := by
  intro i
  have h : (L2593Cq i).toQ - (L2593Lo i).toQ ≤ (L2593Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2593Hwhi : ∀ i, ((L2593Hi i).toQ : ℝ) - ((L2593Cq i).toQ : ℝ) ≤ ((L2593Wq i).toQ : ℝ) := by
  intro i
  have h : (L2593Hi i).toQ - (L2593Cq i).toQ ≤ (L2593Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2593Ctx : NLCtx L2593Cert :=
  mkCtx L2593Cert L2593Hlo L2593Hhi L2593Hwlo L2593Hwhi

/-- **The packed terminal accepts `L2593`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2593Term : pCheckTerm L2593W L2593Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2593TermPos : ∀ x ∈ L2593Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2593Ctx) L2593W_le L2593W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2593Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2593Shape pshapes_len)
    L2593Shape hpos hfoldPS L2593Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2593Bank {x : Fin 6 → ℝ} (hx : x ∈ L2593Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2593TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2594 -/

def L2594Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2594Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2594Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2594Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2594Cert : NLICert6 := mkRad2Cert L2594Lo L2594Hi L2594Cq L2594Wq

def L2594W : Fin 6 → PInt := rad2W L2594Cert

theorem L2594W_le : ∀ i, (L2594Cert.wq i).toQ ≤ (L2594W i).toQ := rad2W_le _

theorem L2594W_nonneg : ∀ i, 0 ≤ (L2594Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2594Wq i).toQ := by fin_cases i <;> norm_num [L2594Wq, QR.toQ]
  exact h

theorem L2594Shape : L2594Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2594Hlo : ∀ i, ((L2594Lo i).toQ : ℝ) ≤ ((L2594Cq i).toQ : ℝ) := by
  intro i
  have h : (L2594Lo i).toQ ≤ (L2594Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2594Hhi : ∀ i, ((L2594Cq i).toQ : ℝ) ≤ ((L2594Hi i).toQ : ℝ) := by
  intro i
  have h : (L2594Cq i).toQ ≤ (L2594Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2594Hwlo : ∀ i, ((L2594Cq i).toQ : ℝ) - ((L2594Lo i).toQ : ℝ) ≤ ((L2594Wq i).toQ : ℝ) := by
  intro i
  have h : (L2594Cq i).toQ - (L2594Lo i).toQ ≤ (L2594Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2594Hwhi : ∀ i, ((L2594Hi i).toQ : ℝ) - ((L2594Cq i).toQ : ℝ) ≤ ((L2594Wq i).toQ : ℝ) := by
  intro i
  have h : (L2594Hi i).toQ - (L2594Cq i).toQ ≤ (L2594Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2594Ctx : NLCtx L2594Cert :=
  mkCtx L2594Cert L2594Hlo L2594Hhi L2594Hwlo L2594Hwhi

/-- **The packed terminal accepts `L2594`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2594Term : pCheckTerm L2594W L2594Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2594TermPos : ∀ x ∈ L2594Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2594Ctx) L2594W_le L2594W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2594Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2594Shape pshapes_len)
    L2594Shape hpos hfoldPS L2594Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2594Bank {x : Fin 6 → ℝ} (hx : x ∈ L2594Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2594TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2595 -/

def L2595Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2595Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2595Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2595Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2595Cert : NLICert6 := mkRad2Cert L2595Lo L2595Hi L2595Cq L2595Wq

def L2595W : Fin 6 → PInt := rad2W L2595Cert

theorem L2595W_le : ∀ i, (L2595Cert.wq i).toQ ≤ (L2595W i).toQ := rad2W_le _

theorem L2595W_nonneg : ∀ i, 0 ≤ (L2595Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2595Wq i).toQ := by fin_cases i <;> norm_num [L2595Wq, QR.toQ]
  exact h

theorem L2595Shape : L2595Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2595Hlo : ∀ i, ((L2595Lo i).toQ : ℝ) ≤ ((L2595Cq i).toQ : ℝ) := by
  intro i
  have h : (L2595Lo i).toQ ≤ (L2595Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2595Hhi : ∀ i, ((L2595Cq i).toQ : ℝ) ≤ ((L2595Hi i).toQ : ℝ) := by
  intro i
  have h : (L2595Cq i).toQ ≤ (L2595Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2595Hwlo : ∀ i, ((L2595Cq i).toQ : ℝ) - ((L2595Lo i).toQ : ℝ) ≤ ((L2595Wq i).toQ : ℝ) := by
  intro i
  have h : (L2595Cq i).toQ - (L2595Lo i).toQ ≤ (L2595Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2595Hwhi : ∀ i, ((L2595Hi i).toQ : ℝ) - ((L2595Cq i).toQ : ℝ) ≤ ((L2595Wq i).toQ : ℝ) := by
  intro i
  have h : (L2595Hi i).toQ - (L2595Cq i).toQ ≤ (L2595Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2595Ctx : NLCtx L2595Cert :=
  mkCtx L2595Cert L2595Hlo L2595Hhi L2595Hwlo L2595Hwhi

/-- **The packed terminal accepts `L2595`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2595Term : pCheckTerm L2595W L2595Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2595TermPos : ∀ x ∈ L2595Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2595Ctx) L2595W_le L2595W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2595Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2595Shape pshapes_len)
    L2595Shape hpos hfoldPS L2595Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2595Bank {x : Fin 6 → ℝ} (hx : x ∈ L2595Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2595TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2596 -/

def L2596Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2596Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2596Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2596Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2596Cert : NLICert6 := mkRad2Cert L2596Lo L2596Hi L2596Cq L2596Wq

def L2596W : Fin 6 → PInt := rad2W L2596Cert

theorem L2596W_le : ∀ i, (L2596Cert.wq i).toQ ≤ (L2596W i).toQ := rad2W_le _

theorem L2596W_nonneg : ∀ i, 0 ≤ (L2596Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2596Wq i).toQ := by fin_cases i <;> norm_num [L2596Wq, QR.toQ]
  exact h

theorem L2596Shape : L2596Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2596Hlo : ∀ i, ((L2596Lo i).toQ : ℝ) ≤ ((L2596Cq i).toQ : ℝ) := by
  intro i
  have h : (L2596Lo i).toQ ≤ (L2596Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2596Hhi : ∀ i, ((L2596Cq i).toQ : ℝ) ≤ ((L2596Hi i).toQ : ℝ) := by
  intro i
  have h : (L2596Cq i).toQ ≤ (L2596Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2596Hwlo : ∀ i, ((L2596Cq i).toQ : ℝ) - ((L2596Lo i).toQ : ℝ) ≤ ((L2596Wq i).toQ : ℝ) := by
  intro i
  have h : (L2596Cq i).toQ - (L2596Lo i).toQ ≤ (L2596Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2596Hwhi : ∀ i, ((L2596Hi i).toQ : ℝ) - ((L2596Cq i).toQ : ℝ) ≤ ((L2596Wq i).toQ : ℝ) := by
  intro i
  have h : (L2596Hi i).toQ - (L2596Cq i).toQ ≤ (L2596Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2596Ctx : NLCtx L2596Cert :=
  mkCtx L2596Cert L2596Hlo L2596Hhi L2596Hwlo L2596Hwhi

/-- **The packed terminal accepts `L2596`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2596Term : pCheckTerm L2596W L2596Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2596TermPos : ∀ x ∈ L2596Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2596Ctx) L2596W_le L2596W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2596Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2596Shape pshapes_len)
    L2596Shape hpos hfoldPS L2596Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2596Bank {x : Fin 6 → ℝ} (hx : x ∈ L2596Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2596TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2597 -/

def L2597Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2597Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2597Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2597Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2597Cert : NLICert6 := mkRad2Cert L2597Lo L2597Hi L2597Cq L2597Wq

def L2597W : Fin 6 → PInt := rad2W L2597Cert

theorem L2597W_le : ∀ i, (L2597Cert.wq i).toQ ≤ (L2597W i).toQ := rad2W_le _

theorem L2597W_nonneg : ∀ i, 0 ≤ (L2597Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2597Wq i).toQ := by fin_cases i <;> norm_num [L2597Wq, QR.toQ]
  exact h

theorem L2597Shape : L2597Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2597Hlo : ∀ i, ((L2597Lo i).toQ : ℝ) ≤ ((L2597Cq i).toQ : ℝ) := by
  intro i
  have h : (L2597Lo i).toQ ≤ (L2597Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2597Hhi : ∀ i, ((L2597Cq i).toQ : ℝ) ≤ ((L2597Hi i).toQ : ℝ) := by
  intro i
  have h : (L2597Cq i).toQ ≤ (L2597Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2597Hwlo : ∀ i, ((L2597Cq i).toQ : ℝ) - ((L2597Lo i).toQ : ℝ) ≤ ((L2597Wq i).toQ : ℝ) := by
  intro i
  have h : (L2597Cq i).toQ - (L2597Lo i).toQ ≤ (L2597Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2597Hwhi : ∀ i, ((L2597Hi i).toQ : ℝ) - ((L2597Cq i).toQ : ℝ) ≤ ((L2597Wq i).toQ : ℝ) := by
  intro i
  have h : (L2597Hi i).toQ - (L2597Cq i).toQ ≤ (L2597Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2597Ctx : NLCtx L2597Cert :=
  mkCtx L2597Cert L2597Hlo L2597Hhi L2597Hwlo L2597Hwhi

/-- **The packed terminal accepts `L2597`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2597Term : pCheckTerm L2597W L2597Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2597TermPos : ∀ x ∈ L2597Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2597Ctx) L2597W_le L2597W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2597Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2597Shape pshapes_len)
    L2597Shape hpos hfoldPS L2597Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2597Bank {x : Fin 6 → ℝ} (hx : x ∈ L2597Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2597TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2598 -/

def L2598Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2598Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2598Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2598Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2598Cert : NLICert6 := mkRad2Cert L2598Lo L2598Hi L2598Cq L2598Wq

def L2598W : Fin 6 → PInt := rad2W L2598Cert

theorem L2598W_le : ∀ i, (L2598Cert.wq i).toQ ≤ (L2598W i).toQ := rad2W_le _

theorem L2598W_nonneg : ∀ i, 0 ≤ (L2598Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2598Wq i).toQ := by fin_cases i <;> norm_num [L2598Wq, QR.toQ]
  exact h

theorem L2598Shape : L2598Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2598Hlo : ∀ i, ((L2598Lo i).toQ : ℝ) ≤ ((L2598Cq i).toQ : ℝ) := by
  intro i
  have h : (L2598Lo i).toQ ≤ (L2598Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2598Hhi : ∀ i, ((L2598Cq i).toQ : ℝ) ≤ ((L2598Hi i).toQ : ℝ) := by
  intro i
  have h : (L2598Cq i).toQ ≤ (L2598Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2598Hwlo : ∀ i, ((L2598Cq i).toQ : ℝ) - ((L2598Lo i).toQ : ℝ) ≤ ((L2598Wq i).toQ : ℝ) := by
  intro i
  have h : (L2598Cq i).toQ - (L2598Lo i).toQ ≤ (L2598Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2598Hwhi : ∀ i, ((L2598Hi i).toQ : ℝ) - ((L2598Cq i).toQ : ℝ) ≤ ((L2598Wq i).toQ : ℝ) := by
  intro i
  have h : (L2598Hi i).toQ - (L2598Cq i).toQ ≤ (L2598Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2598Ctx : NLCtx L2598Cert :=
  mkCtx L2598Cert L2598Hlo L2598Hhi L2598Hwlo L2598Hwhi

/-- **The packed terminal accepts `L2598`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2598Term : pCheckTerm L2598W L2598Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2598TermPos : ∀ x ∈ L2598Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2598Ctx) L2598W_le L2598W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2598Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2598Shape pshapes_len)
    L2598Shape hpos hfoldPS L2598Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2598Bank {x : Fin 6 → ℝ} (hx : x ∈ L2598Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2598TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2599 -/

def L2599Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2599Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2599Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2599Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2599Cert : NLICert6 := mkRad2Cert L2599Lo L2599Hi L2599Cq L2599Wq

def L2599W : Fin 6 → PInt := rad2W L2599Cert

theorem L2599W_le : ∀ i, (L2599Cert.wq i).toQ ≤ (L2599W i).toQ := rad2W_le _

theorem L2599W_nonneg : ∀ i, 0 ≤ (L2599Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2599Wq i).toQ := by fin_cases i <;> norm_num [L2599Wq, QR.toQ]
  exact h

theorem L2599Shape : L2599Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2599Hlo : ∀ i, ((L2599Lo i).toQ : ℝ) ≤ ((L2599Cq i).toQ : ℝ) := by
  intro i
  have h : (L2599Lo i).toQ ≤ (L2599Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2599Hhi : ∀ i, ((L2599Cq i).toQ : ℝ) ≤ ((L2599Hi i).toQ : ℝ) := by
  intro i
  have h : (L2599Cq i).toQ ≤ (L2599Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2599Hwlo : ∀ i, ((L2599Cq i).toQ : ℝ) - ((L2599Lo i).toQ : ℝ) ≤ ((L2599Wq i).toQ : ℝ) := by
  intro i
  have h : (L2599Cq i).toQ - (L2599Lo i).toQ ≤ (L2599Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2599Hwhi : ∀ i, ((L2599Hi i).toQ : ℝ) - ((L2599Cq i).toQ : ℝ) ≤ ((L2599Wq i).toQ : ℝ) := by
  intro i
  have h : (L2599Hi i).toQ - (L2599Cq i).toQ ≤ (L2599Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2599Ctx : NLCtx L2599Cert :=
  mkCtx L2599Cert L2599Hlo L2599Hhi L2599Hwlo L2599Hwhi

/-- **The packed terminal accepts `L2599`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2599Term : pCheckTerm L2599W L2599Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2599TermPos : ∀ x ∈ L2599Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2599Ctx) L2599W_le L2599W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2599Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2599Shape pshapes_len)
    L2599Shape hpos hfoldPS L2599Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2599Bank {x : Fin 6 → ℝ} (hx : x ∈ L2599Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2599TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2600 -/

def L2600Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2600Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2600Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2600Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2600Cert : NLICert6 := mkRad2Cert L2600Lo L2600Hi L2600Cq L2600Wq

def L2600W : Fin 6 → PInt := rad2W L2600Cert

theorem L2600W_le : ∀ i, (L2600Cert.wq i).toQ ≤ (L2600W i).toQ := rad2W_le _

theorem L2600W_nonneg : ∀ i, 0 ≤ (L2600Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2600Wq i).toQ := by fin_cases i <;> norm_num [L2600Wq, QR.toQ]
  exact h

theorem L2600Shape : L2600Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2600Hlo : ∀ i, ((L2600Lo i).toQ : ℝ) ≤ ((L2600Cq i).toQ : ℝ) := by
  intro i
  have h : (L2600Lo i).toQ ≤ (L2600Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2600Hhi : ∀ i, ((L2600Cq i).toQ : ℝ) ≤ ((L2600Hi i).toQ : ℝ) := by
  intro i
  have h : (L2600Cq i).toQ ≤ (L2600Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2600Hwlo : ∀ i, ((L2600Cq i).toQ : ℝ) - ((L2600Lo i).toQ : ℝ) ≤ ((L2600Wq i).toQ : ℝ) := by
  intro i
  have h : (L2600Cq i).toQ - (L2600Lo i).toQ ≤ (L2600Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2600Hwhi : ∀ i, ((L2600Hi i).toQ : ℝ) - ((L2600Cq i).toQ : ℝ) ≤ ((L2600Wq i).toQ : ℝ) := by
  intro i
  have h : (L2600Hi i).toQ - (L2600Cq i).toQ ≤ (L2600Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2600Ctx : NLCtx L2600Cert :=
  mkCtx L2600Cert L2600Hlo L2600Hhi L2600Hwlo L2600Hwhi

/-- **The packed terminal accepts `L2600`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2600Term : pCheckTerm L2600W L2600Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2600TermPos : ∀ x ∈ L2600Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2600Ctx) L2600W_le L2600W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2600Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2600Shape pshapes_len)
    L2600Shape hpos hfoldPS L2600Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2600Bank {x : Fin 6 → ℝ} (hx : x ∈ L2600Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2600TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2601 -/

def L2601Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2601Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2601Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2601Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2601Cert : NLICert6 := mkRad2Cert L2601Lo L2601Hi L2601Cq L2601Wq

def L2601W : Fin 6 → PInt := rad2W L2601Cert

theorem L2601W_le : ∀ i, (L2601Cert.wq i).toQ ≤ (L2601W i).toQ := rad2W_le _

theorem L2601W_nonneg : ∀ i, 0 ≤ (L2601Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2601Wq i).toQ := by fin_cases i <;> norm_num [L2601Wq, QR.toQ]
  exact h

theorem L2601Shape : L2601Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2601Hlo : ∀ i, ((L2601Lo i).toQ : ℝ) ≤ ((L2601Cq i).toQ : ℝ) := by
  intro i
  have h : (L2601Lo i).toQ ≤ (L2601Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2601Hhi : ∀ i, ((L2601Cq i).toQ : ℝ) ≤ ((L2601Hi i).toQ : ℝ) := by
  intro i
  have h : (L2601Cq i).toQ ≤ (L2601Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2601Hwlo : ∀ i, ((L2601Cq i).toQ : ℝ) - ((L2601Lo i).toQ : ℝ) ≤ ((L2601Wq i).toQ : ℝ) := by
  intro i
  have h : (L2601Cq i).toQ - (L2601Lo i).toQ ≤ (L2601Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2601Hwhi : ∀ i, ((L2601Hi i).toQ : ℝ) - ((L2601Cq i).toQ : ℝ) ≤ ((L2601Wq i).toQ : ℝ) := by
  intro i
  have h : (L2601Hi i).toQ - (L2601Cq i).toQ ≤ (L2601Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2601Ctx : NLCtx L2601Cert :=
  mkCtx L2601Cert L2601Hlo L2601Hhi L2601Hwlo L2601Hwhi

/-- **The packed terminal accepts `L2601`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2601Term : pCheckTerm L2601W L2601Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2601TermPos : ∀ x ∈ L2601Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2601Ctx) L2601W_le L2601W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2601Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2601Shape pshapes_len)
    L2601Shape hpos hfoldPS L2601Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2601Bank {x : Fin 6 → ℝ} (hx : x ∈ L2601Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2601TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2602 -/

def L2602Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2602Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2602Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2602Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2602Cert : NLICert6 := mkRad2Cert L2602Lo L2602Hi L2602Cq L2602Wq

def L2602W : Fin 6 → PInt := rad2W L2602Cert

theorem L2602W_le : ∀ i, (L2602Cert.wq i).toQ ≤ (L2602W i).toQ := rad2W_le _

theorem L2602W_nonneg : ∀ i, 0 ≤ (L2602Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2602Wq i).toQ := by fin_cases i <;> norm_num [L2602Wq, QR.toQ]
  exact h

theorem L2602Shape : L2602Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2602Hlo : ∀ i, ((L2602Lo i).toQ : ℝ) ≤ ((L2602Cq i).toQ : ℝ) := by
  intro i
  have h : (L2602Lo i).toQ ≤ (L2602Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2602Hhi : ∀ i, ((L2602Cq i).toQ : ℝ) ≤ ((L2602Hi i).toQ : ℝ) := by
  intro i
  have h : (L2602Cq i).toQ ≤ (L2602Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2602Hwlo : ∀ i, ((L2602Cq i).toQ : ℝ) - ((L2602Lo i).toQ : ℝ) ≤ ((L2602Wq i).toQ : ℝ) := by
  intro i
  have h : (L2602Cq i).toQ - (L2602Lo i).toQ ≤ (L2602Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2602Hwhi : ∀ i, ((L2602Hi i).toQ : ℝ) - ((L2602Cq i).toQ : ℝ) ≤ ((L2602Wq i).toQ : ℝ) := by
  intro i
  have h : (L2602Hi i).toQ - (L2602Cq i).toQ ≤ (L2602Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2602Ctx : NLCtx L2602Cert :=
  mkCtx L2602Cert L2602Hlo L2602Hhi L2602Hwlo L2602Hwhi

/-- **The packed terminal accepts `L2602`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2602Term : pCheckTerm L2602W L2602Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2602TermPos : ∀ x ∈ L2602Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2602Ctx) L2602W_le L2602W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2602Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2602Shape pshapes_len)
    L2602Shape hpos hfoldPS L2602Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2602Bank {x : Fin 6 → ℝ} (hx : x ∈ L2602Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2602TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2603 -/

def L2603Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2603Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2603Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2603Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2603Cert : NLICert6 := mkRad2Cert L2603Lo L2603Hi L2603Cq L2603Wq

def L2603W : Fin 6 → PInt := rad2W L2603Cert

theorem L2603W_le : ∀ i, (L2603Cert.wq i).toQ ≤ (L2603W i).toQ := rad2W_le _

theorem L2603W_nonneg : ∀ i, 0 ≤ (L2603Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2603Wq i).toQ := by fin_cases i <;> norm_num [L2603Wq, QR.toQ]
  exact h

theorem L2603Shape : L2603Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2603Hlo : ∀ i, ((L2603Lo i).toQ : ℝ) ≤ ((L2603Cq i).toQ : ℝ) := by
  intro i
  have h : (L2603Lo i).toQ ≤ (L2603Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2603Hhi : ∀ i, ((L2603Cq i).toQ : ℝ) ≤ ((L2603Hi i).toQ : ℝ) := by
  intro i
  have h : (L2603Cq i).toQ ≤ (L2603Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2603Hwlo : ∀ i, ((L2603Cq i).toQ : ℝ) - ((L2603Lo i).toQ : ℝ) ≤ ((L2603Wq i).toQ : ℝ) := by
  intro i
  have h : (L2603Cq i).toQ - (L2603Lo i).toQ ≤ (L2603Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2603Hwhi : ∀ i, ((L2603Hi i).toQ : ℝ) - ((L2603Cq i).toQ : ℝ) ≤ ((L2603Wq i).toQ : ℝ) := by
  intro i
  have h : (L2603Hi i).toQ - (L2603Cq i).toQ ≤ (L2603Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2603Ctx : NLCtx L2603Cert :=
  mkCtx L2603Cert L2603Hlo L2603Hhi L2603Hwlo L2603Hwhi

/-- **The packed terminal accepts `L2603`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2603Term : pCheckTerm L2603W L2603Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2603TermPos : ∀ x ∈ L2603Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2603Ctx) L2603W_le L2603W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2603Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2603Shape pshapes_len)
    L2603Shape hpos hfoldPS L2603Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2603Bank {x : Fin 6 → ℝ} (hx : x ∈ L2603Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2603TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2604 -/

def L2604Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2604Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2604Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2604Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2604Cert : NLICert6 := mkRad2Cert L2604Lo L2604Hi L2604Cq L2604Wq

def L2604W : Fin 6 → PInt := rad2W L2604Cert

theorem L2604W_le : ∀ i, (L2604Cert.wq i).toQ ≤ (L2604W i).toQ := rad2W_le _

theorem L2604W_nonneg : ∀ i, 0 ≤ (L2604Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2604Wq i).toQ := by fin_cases i <;> norm_num [L2604Wq, QR.toQ]
  exact h

theorem L2604Shape : L2604Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2604Hlo : ∀ i, ((L2604Lo i).toQ : ℝ) ≤ ((L2604Cq i).toQ : ℝ) := by
  intro i
  have h : (L2604Lo i).toQ ≤ (L2604Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2604Hhi : ∀ i, ((L2604Cq i).toQ : ℝ) ≤ ((L2604Hi i).toQ : ℝ) := by
  intro i
  have h : (L2604Cq i).toQ ≤ (L2604Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2604Hwlo : ∀ i, ((L2604Cq i).toQ : ℝ) - ((L2604Lo i).toQ : ℝ) ≤ ((L2604Wq i).toQ : ℝ) := by
  intro i
  have h : (L2604Cq i).toQ - (L2604Lo i).toQ ≤ (L2604Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2604Hwhi : ∀ i, ((L2604Hi i).toQ : ℝ) - ((L2604Cq i).toQ : ℝ) ≤ ((L2604Wq i).toQ : ℝ) := by
  intro i
  have h : (L2604Hi i).toQ - (L2604Cq i).toQ ≤ (L2604Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2604Ctx : NLCtx L2604Cert :=
  mkCtx L2604Cert L2604Hlo L2604Hhi L2604Hwlo L2604Hwhi

/-- **The packed terminal accepts `L2604`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2604Term : pCheckTerm L2604W L2604Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2604TermPos : ∀ x ∈ L2604Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2604Ctx) L2604W_le L2604W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2604Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2604Shape pshapes_len)
    L2604Shape hpos hfoldPS L2604Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2604Bank {x : Fin 6 → ℝ} (hx : x ∈ L2604Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2604TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2605 -/

def L2605Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2605Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2605Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2605Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2605Cert : NLICert6 := mkRad2Cert L2605Lo L2605Hi L2605Cq L2605Wq

def L2605W : Fin 6 → PInt := rad2W L2605Cert

theorem L2605W_le : ∀ i, (L2605Cert.wq i).toQ ≤ (L2605W i).toQ := rad2W_le _

theorem L2605W_nonneg : ∀ i, 0 ≤ (L2605Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2605Wq i).toQ := by fin_cases i <;> norm_num [L2605Wq, QR.toQ]
  exact h

theorem L2605Shape : L2605Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2605Hlo : ∀ i, ((L2605Lo i).toQ : ℝ) ≤ ((L2605Cq i).toQ : ℝ) := by
  intro i
  have h : (L2605Lo i).toQ ≤ (L2605Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2605Hhi : ∀ i, ((L2605Cq i).toQ : ℝ) ≤ ((L2605Hi i).toQ : ℝ) := by
  intro i
  have h : (L2605Cq i).toQ ≤ (L2605Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2605Hwlo : ∀ i, ((L2605Cq i).toQ : ℝ) - ((L2605Lo i).toQ : ℝ) ≤ ((L2605Wq i).toQ : ℝ) := by
  intro i
  have h : (L2605Cq i).toQ - (L2605Lo i).toQ ≤ (L2605Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2605Hwhi : ∀ i, ((L2605Hi i).toQ : ℝ) - ((L2605Cq i).toQ : ℝ) ≤ ((L2605Wq i).toQ : ℝ) := by
  intro i
  have h : (L2605Hi i).toQ - (L2605Cq i).toQ ≤ (L2605Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2605Ctx : NLCtx L2605Cert :=
  mkCtx L2605Cert L2605Hlo L2605Hhi L2605Hwlo L2605Hwhi

/-- **The packed terminal accepts `L2605`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2605Term : pCheckTerm L2605W L2605Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2605TermPos : ∀ x ∈ L2605Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2605Ctx) L2605W_le L2605W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2605Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2605Shape pshapes_len)
    L2605Shape hpos hfoldPS L2605Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2605Bank {x : Fin 6 → ℝ} (hx : x ∈ L2605Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2605TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2606 -/

def L2606Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2606Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2606Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2606Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2606Cert : NLICert6 := mkRad2Cert L2606Lo L2606Hi L2606Cq L2606Wq

def L2606W : Fin 6 → PInt := rad2W L2606Cert

theorem L2606W_le : ∀ i, (L2606Cert.wq i).toQ ≤ (L2606W i).toQ := rad2W_le _

theorem L2606W_nonneg : ∀ i, 0 ≤ (L2606Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2606Wq i).toQ := by fin_cases i <;> norm_num [L2606Wq, QR.toQ]
  exact h

theorem L2606Shape : L2606Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2606Hlo : ∀ i, ((L2606Lo i).toQ : ℝ) ≤ ((L2606Cq i).toQ : ℝ) := by
  intro i
  have h : (L2606Lo i).toQ ≤ (L2606Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2606Hhi : ∀ i, ((L2606Cq i).toQ : ℝ) ≤ ((L2606Hi i).toQ : ℝ) := by
  intro i
  have h : (L2606Cq i).toQ ≤ (L2606Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2606Hwlo : ∀ i, ((L2606Cq i).toQ : ℝ) - ((L2606Lo i).toQ : ℝ) ≤ ((L2606Wq i).toQ : ℝ) := by
  intro i
  have h : (L2606Cq i).toQ - (L2606Lo i).toQ ≤ (L2606Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2606Hwhi : ∀ i, ((L2606Hi i).toQ : ℝ) - ((L2606Cq i).toQ : ℝ) ≤ ((L2606Wq i).toQ : ℝ) := by
  intro i
  have h : (L2606Hi i).toQ - (L2606Cq i).toQ ≤ (L2606Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2606Ctx : NLCtx L2606Cert :=
  mkCtx L2606Cert L2606Hlo L2606Hhi L2606Hwlo L2606Hwhi

/-- **The packed terminal accepts `L2606`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2606Term : pCheckTerm L2606W L2606Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2606TermPos : ∀ x ∈ L2606Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2606Ctx) L2606W_le L2606W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2606Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2606Shape pshapes_len)
    L2606Shape hpos hfoldPS L2606Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2606Bank {x : Fin 6 → ℝ} (hx : x ∈ L2606Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2606TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2607 -/

def L2607Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2607Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2607Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2607Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2607Cert : NLICert6 := mkRad2Cert L2607Lo L2607Hi L2607Cq L2607Wq

def L2607W : Fin 6 → PInt := rad2W L2607Cert

theorem L2607W_le : ∀ i, (L2607Cert.wq i).toQ ≤ (L2607W i).toQ := rad2W_le _

theorem L2607W_nonneg : ∀ i, 0 ≤ (L2607Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2607Wq i).toQ := by fin_cases i <;> norm_num [L2607Wq, QR.toQ]
  exact h

theorem L2607Shape : L2607Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2607Hlo : ∀ i, ((L2607Lo i).toQ : ℝ) ≤ ((L2607Cq i).toQ : ℝ) := by
  intro i
  have h : (L2607Lo i).toQ ≤ (L2607Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2607Hhi : ∀ i, ((L2607Cq i).toQ : ℝ) ≤ ((L2607Hi i).toQ : ℝ) := by
  intro i
  have h : (L2607Cq i).toQ ≤ (L2607Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2607Hwlo : ∀ i, ((L2607Cq i).toQ : ℝ) - ((L2607Lo i).toQ : ℝ) ≤ ((L2607Wq i).toQ : ℝ) := by
  intro i
  have h : (L2607Cq i).toQ - (L2607Lo i).toQ ≤ (L2607Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2607Hwhi : ∀ i, ((L2607Hi i).toQ : ℝ) - ((L2607Cq i).toQ : ℝ) ≤ ((L2607Wq i).toQ : ℝ) := by
  intro i
  have h : (L2607Hi i).toQ - (L2607Cq i).toQ ≤ (L2607Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2607Ctx : NLCtx L2607Cert :=
  mkCtx L2607Cert L2607Hlo L2607Hhi L2607Hwlo L2607Hwhi

/-- **The packed terminal accepts `L2607`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2607Term : pCheckTerm L2607W L2607Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2607TermPos : ∀ x ∈ L2607Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2607Ctx) L2607W_le L2607W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2607Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2607Shape pshapes_len)
    L2607Shape hpos hfoldPS L2607Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2607Bank {x : Fin 6 → ℝ} (hx : x ∈ L2607Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2607TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
