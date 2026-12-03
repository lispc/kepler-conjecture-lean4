/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_200 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3200 -/

def L3200Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3200Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3200Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3200Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3200Cert : NLICert6 := mkRad2Cert L3200Lo L3200Hi L3200Cq L3200Wq

def L3200W : Fin 6 → PInt := rad2W L3200Cert

theorem L3200W_le : ∀ i, (L3200Cert.wq i).toQ ≤ (L3200W i).toQ := rad2W_le _

theorem L3200W_nonneg : ∀ i, 0 ≤ (L3200Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3200Wq i).toQ := by fin_cases i <;> norm_num [L3200Wq, QR.toQ]
  exact h

theorem L3200Shape : L3200Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3200Hlo : ∀ i, ((L3200Lo i).toQ : ℝ) ≤ ((L3200Cq i).toQ : ℝ) := by
  intro i
  have h : (L3200Lo i).toQ ≤ (L3200Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3200Hhi : ∀ i, ((L3200Cq i).toQ : ℝ) ≤ ((L3200Hi i).toQ : ℝ) := by
  intro i
  have h : (L3200Cq i).toQ ≤ (L3200Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3200Hwlo : ∀ i, ((L3200Cq i).toQ : ℝ) - ((L3200Lo i).toQ : ℝ) ≤ ((L3200Wq i).toQ : ℝ) := by
  intro i
  have h : (L3200Cq i).toQ - (L3200Lo i).toQ ≤ (L3200Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3200Hwhi : ∀ i, ((L3200Hi i).toQ : ℝ) - ((L3200Cq i).toQ : ℝ) ≤ ((L3200Wq i).toQ : ℝ) := by
  intro i
  have h : (L3200Hi i).toQ - (L3200Cq i).toQ ≤ (L3200Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3200Ctx : NLCtx L3200Cert :=
  mkCtx L3200Cert L3200Hlo L3200Hhi L3200Hwlo L3200Hwhi

/-- **The packed terminal accepts `L3200`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3200Term : pCheckTerm L3200W L3200Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3200TermPos : ∀ x ∈ L3200Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3200Ctx) L3200W_le L3200W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3200Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3200Shape pshapes_len)
    L3200Shape hpos hfoldPS L3200Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3200Bank {x : Fin 6 → ℝ} (hx : x ∈ L3200Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3200TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3201 -/

def L3201Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3201Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3201Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3201Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3201Cert : NLICert6 := mkRad2Cert L3201Lo L3201Hi L3201Cq L3201Wq

def L3201W : Fin 6 → PInt := rad2W L3201Cert

theorem L3201W_le : ∀ i, (L3201Cert.wq i).toQ ≤ (L3201W i).toQ := rad2W_le _

theorem L3201W_nonneg : ∀ i, 0 ≤ (L3201Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3201Wq i).toQ := by fin_cases i <;> norm_num [L3201Wq, QR.toQ]
  exact h

theorem L3201Shape : L3201Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3201Hlo : ∀ i, ((L3201Lo i).toQ : ℝ) ≤ ((L3201Cq i).toQ : ℝ) := by
  intro i
  have h : (L3201Lo i).toQ ≤ (L3201Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3201Hhi : ∀ i, ((L3201Cq i).toQ : ℝ) ≤ ((L3201Hi i).toQ : ℝ) := by
  intro i
  have h : (L3201Cq i).toQ ≤ (L3201Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3201Hwlo : ∀ i, ((L3201Cq i).toQ : ℝ) - ((L3201Lo i).toQ : ℝ) ≤ ((L3201Wq i).toQ : ℝ) := by
  intro i
  have h : (L3201Cq i).toQ - (L3201Lo i).toQ ≤ (L3201Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3201Hwhi : ∀ i, ((L3201Hi i).toQ : ℝ) - ((L3201Cq i).toQ : ℝ) ≤ ((L3201Wq i).toQ : ℝ) := by
  intro i
  have h : (L3201Hi i).toQ - (L3201Cq i).toQ ≤ (L3201Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3201Ctx : NLCtx L3201Cert :=
  mkCtx L3201Cert L3201Hlo L3201Hhi L3201Hwlo L3201Hwhi

/-- **The packed terminal accepts `L3201`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3201Term : pCheckTerm L3201W L3201Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3201TermPos : ∀ x ∈ L3201Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3201Ctx) L3201W_le L3201W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3201Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3201Shape pshapes_len)
    L3201Shape hpos hfoldPS L3201Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3201Bank {x : Fin 6 → ℝ} (hx : x ∈ L3201Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3201TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3202 -/

def L3202Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3202Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3202Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(202897 : Int), 99999⟩]
def L3202Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3202Cert : NLICert6 := mkRad2Cert L3202Lo L3202Hi L3202Cq L3202Wq

def L3202W : Fin 6 → PInt := rad2W L3202Cert

theorem L3202W_le : ∀ i, (L3202Cert.wq i).toQ ≤ (L3202W i).toQ := rad2W_le _

theorem L3202W_nonneg : ∀ i, 0 ≤ (L3202Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3202Wq i).toQ := by fin_cases i <;> norm_num [L3202Wq, QR.toQ]
  exact h

theorem L3202Shape : L3202Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3202Hlo : ∀ i, ((L3202Lo i).toQ : ℝ) ≤ ((L3202Cq i).toQ : ℝ) := by
  intro i
  have h : (L3202Lo i).toQ ≤ (L3202Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3202Hhi : ∀ i, ((L3202Cq i).toQ : ℝ) ≤ ((L3202Hi i).toQ : ℝ) := by
  intro i
  have h : (L3202Cq i).toQ ≤ (L3202Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3202Hwlo : ∀ i, ((L3202Cq i).toQ : ℝ) - ((L3202Lo i).toQ : ℝ) ≤ ((L3202Wq i).toQ : ℝ) := by
  intro i
  have h : (L3202Cq i).toQ - (L3202Lo i).toQ ≤ (L3202Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3202Hwhi : ∀ i, ((L3202Hi i).toQ : ℝ) - ((L3202Cq i).toQ : ℝ) ≤ ((L3202Wq i).toQ : ℝ) := by
  intro i
  have h : (L3202Hi i).toQ - (L3202Cq i).toQ ≤ (L3202Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3202Ctx : NLCtx L3202Cert :=
  mkCtx L3202Cert L3202Hlo L3202Hhi L3202Hwlo L3202Hwhi

/-- **The packed terminal accepts `L3202`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3202Term : pCheckTerm L3202W L3202Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3202TermPos : ∀ x ∈ L3202Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3202Ctx) L3202W_le L3202W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3202Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3202Shape pshapes_len)
    L3202Shape hpos hfoldPS L3202Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3202Bank {x : Fin 6 → ℝ} (hx : x ∈ L3202Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3202TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3203 -/

def L3203Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3203Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3203Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(208691 : Int), 99999⟩]
def L3203Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3203Cert : NLICert6 := mkRad2Cert L3203Lo L3203Hi L3203Cq L3203Wq

def L3203W : Fin 6 → PInt := rad2W L3203Cert

theorem L3203W_le : ∀ i, (L3203Cert.wq i).toQ ≤ (L3203W i).toQ := rad2W_le _

theorem L3203W_nonneg : ∀ i, 0 ≤ (L3203Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3203Wq i).toQ := by fin_cases i <;> norm_num [L3203Wq, QR.toQ]
  exact h

theorem L3203Shape : L3203Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3203Hlo : ∀ i, ((L3203Lo i).toQ : ℝ) ≤ ((L3203Cq i).toQ : ℝ) := by
  intro i
  have h : (L3203Lo i).toQ ≤ (L3203Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3203Hhi : ∀ i, ((L3203Cq i).toQ : ℝ) ≤ ((L3203Hi i).toQ : ℝ) := by
  intro i
  have h : (L3203Cq i).toQ ≤ (L3203Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3203Hwlo : ∀ i, ((L3203Cq i).toQ : ℝ) - ((L3203Lo i).toQ : ℝ) ≤ ((L3203Wq i).toQ : ℝ) := by
  intro i
  have h : (L3203Cq i).toQ - (L3203Lo i).toQ ≤ (L3203Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3203Hwhi : ∀ i, ((L3203Hi i).toQ : ℝ) - ((L3203Cq i).toQ : ℝ) ≤ ((L3203Wq i).toQ : ℝ) := by
  intro i
  have h : (L3203Hi i).toQ - (L3203Cq i).toQ ≤ (L3203Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3203Ctx : NLCtx L3203Cert :=
  mkCtx L3203Cert L3203Hlo L3203Hhi L3203Hwlo L3203Hwhi

/-- **The packed terminal accepts `L3203`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3203Term : pCheckTerm L3203W L3203Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3203TermPos : ∀ x ∈ L3203Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3203Ctx) L3203W_le L3203W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3203Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3203Shape pshapes_len)
    L3203Shape hpos hfoldPS L3203Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3203Bank {x : Fin 6 → ℝ} (hx : x ∈ L3203Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3203TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3204 -/

def L3204Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3204Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3204Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(208691 : Int), 99999⟩]
def L3204Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3204Cert : NLICert6 := mkRad2Cert L3204Lo L3204Hi L3204Cq L3204Wq

def L3204W : Fin 6 → PInt := rad2W L3204Cert

theorem L3204W_le : ∀ i, (L3204Cert.wq i).toQ ≤ (L3204W i).toQ := rad2W_le _

theorem L3204W_nonneg : ∀ i, 0 ≤ (L3204Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3204Wq i).toQ := by fin_cases i <;> norm_num [L3204Wq, QR.toQ]
  exact h

theorem L3204Shape : L3204Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3204Hlo : ∀ i, ((L3204Lo i).toQ : ℝ) ≤ ((L3204Cq i).toQ : ℝ) := by
  intro i
  have h : (L3204Lo i).toQ ≤ (L3204Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3204Hhi : ∀ i, ((L3204Cq i).toQ : ℝ) ≤ ((L3204Hi i).toQ : ℝ) := by
  intro i
  have h : (L3204Cq i).toQ ≤ (L3204Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3204Hwlo : ∀ i, ((L3204Cq i).toQ : ℝ) - ((L3204Lo i).toQ : ℝ) ≤ ((L3204Wq i).toQ : ℝ) := by
  intro i
  have h : (L3204Cq i).toQ - (L3204Lo i).toQ ≤ (L3204Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3204Hwhi : ∀ i, ((L3204Hi i).toQ : ℝ) - ((L3204Cq i).toQ : ℝ) ≤ ((L3204Wq i).toQ : ℝ) := by
  intro i
  have h : (L3204Hi i).toQ - (L3204Cq i).toQ ≤ (L3204Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3204Ctx : NLCtx L3204Cert :=
  mkCtx L3204Cert L3204Hlo L3204Hhi L3204Hwlo L3204Hwhi

/-- **The packed terminal accepts `L3204`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3204Term : pCheckTerm L3204W L3204Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3204TermPos : ∀ x ∈ L3204Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3204Ctx) L3204W_le L3204W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3204Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3204Shape pshapes_len)
    L3204Shape hpos hfoldPS L3204Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3204Bank {x : Fin 6 → ℝ} (hx : x ∈ L3204Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3204TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3205 -/

def L3205Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3205Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3205Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3205Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3205Cert : NLICert6 := mkRad2Cert L3205Lo L3205Hi L3205Cq L3205Wq

def L3205W : Fin 6 → PInt := rad2W L3205Cert

theorem L3205W_le : ∀ i, (L3205Cert.wq i).toQ ≤ (L3205W i).toQ := rad2W_le _

theorem L3205W_nonneg : ∀ i, 0 ≤ (L3205Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3205Wq i).toQ := by fin_cases i <;> norm_num [L3205Wq, QR.toQ]
  exact h

theorem L3205Shape : L3205Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3205Hlo : ∀ i, ((L3205Lo i).toQ : ℝ) ≤ ((L3205Cq i).toQ : ℝ) := by
  intro i
  have h : (L3205Lo i).toQ ≤ (L3205Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3205Hhi : ∀ i, ((L3205Cq i).toQ : ℝ) ≤ ((L3205Hi i).toQ : ℝ) := by
  intro i
  have h : (L3205Cq i).toQ ≤ (L3205Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3205Hwlo : ∀ i, ((L3205Cq i).toQ : ℝ) - ((L3205Lo i).toQ : ℝ) ≤ ((L3205Wq i).toQ : ℝ) := by
  intro i
  have h : (L3205Cq i).toQ - (L3205Lo i).toQ ≤ (L3205Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3205Hwhi : ∀ i, ((L3205Hi i).toQ : ℝ) - ((L3205Cq i).toQ : ℝ) ≤ ((L3205Wq i).toQ : ℝ) := by
  intro i
  have h : (L3205Hi i).toQ - (L3205Cq i).toQ ≤ (L3205Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3205Ctx : NLCtx L3205Cert :=
  mkCtx L3205Cert L3205Hlo L3205Hhi L3205Hwlo L3205Hwhi

/-- **The packed terminal accepts `L3205`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3205Term : pCheckTerm L3205W L3205Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3205TermPos : ∀ x ∈ L3205Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3205Ctx) L3205W_le L3205W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3205Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3205Shape pshapes_len)
    L3205Shape hpos hfoldPS L3205Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3205Bank {x : Fin 6 → ℝ} (hx : x ∈ L3205Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3205TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3206 -/

def L3206Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3206Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3206Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3206Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3206Cert : NLICert6 := mkRad2Cert L3206Lo L3206Hi L3206Cq L3206Wq

def L3206W : Fin 6 → PInt := rad2W L3206Cert

theorem L3206W_le : ∀ i, (L3206Cert.wq i).toQ ≤ (L3206W i).toQ := rad2W_le _

theorem L3206W_nonneg : ∀ i, 0 ≤ (L3206Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3206Wq i).toQ := by fin_cases i <;> norm_num [L3206Wq, QR.toQ]
  exact h

theorem L3206Shape : L3206Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3206Hlo : ∀ i, ((L3206Lo i).toQ : ℝ) ≤ ((L3206Cq i).toQ : ℝ) := by
  intro i
  have h : (L3206Lo i).toQ ≤ (L3206Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3206Hhi : ∀ i, ((L3206Cq i).toQ : ℝ) ≤ ((L3206Hi i).toQ : ℝ) := by
  intro i
  have h : (L3206Cq i).toQ ≤ (L3206Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3206Hwlo : ∀ i, ((L3206Cq i).toQ : ℝ) - ((L3206Lo i).toQ : ℝ) ≤ ((L3206Wq i).toQ : ℝ) := by
  intro i
  have h : (L3206Cq i).toQ - (L3206Lo i).toQ ≤ (L3206Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3206Hwhi : ∀ i, ((L3206Hi i).toQ : ℝ) - ((L3206Cq i).toQ : ℝ) ≤ ((L3206Wq i).toQ : ℝ) := by
  intro i
  have h : (L3206Hi i).toQ - (L3206Cq i).toQ ≤ (L3206Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3206Ctx : NLCtx L3206Cert :=
  mkCtx L3206Cert L3206Hlo L3206Hhi L3206Hwlo L3206Hwhi

/-- **The packed terminal accepts `L3206`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3206Term : pCheckTerm L3206W L3206Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3206TermPos : ∀ x ∈ L3206Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3206Ctx) L3206W_le L3206W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3206Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3206Shape pshapes_len)
    L3206Shape hpos hfoldPS L3206Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3206Bank {x : Fin 6 → ℝ} (hx : x ∈ L3206Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3206TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3207 -/

def L3207Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3207Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3207Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3207Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3207Cert : NLICert6 := mkRad2Cert L3207Lo L3207Hi L3207Cq L3207Wq

def L3207W : Fin 6 → PInt := rad2W L3207Cert

theorem L3207W_le : ∀ i, (L3207Cert.wq i).toQ ≤ (L3207W i).toQ := rad2W_le _

theorem L3207W_nonneg : ∀ i, 0 ≤ (L3207Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3207Wq i).toQ := by fin_cases i <;> norm_num [L3207Wq, QR.toQ]
  exact h

theorem L3207Shape : L3207Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3207Hlo : ∀ i, ((L3207Lo i).toQ : ℝ) ≤ ((L3207Cq i).toQ : ℝ) := by
  intro i
  have h : (L3207Lo i).toQ ≤ (L3207Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3207Hhi : ∀ i, ((L3207Cq i).toQ : ℝ) ≤ ((L3207Hi i).toQ : ℝ) := by
  intro i
  have h : (L3207Cq i).toQ ≤ (L3207Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3207Hwlo : ∀ i, ((L3207Cq i).toQ : ℝ) - ((L3207Lo i).toQ : ℝ) ≤ ((L3207Wq i).toQ : ℝ) := by
  intro i
  have h : (L3207Cq i).toQ - (L3207Lo i).toQ ≤ (L3207Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3207Hwhi : ∀ i, ((L3207Hi i).toQ : ℝ) - ((L3207Cq i).toQ : ℝ) ≤ ((L3207Wq i).toQ : ℝ) := by
  intro i
  have h : (L3207Hi i).toQ - (L3207Cq i).toQ ≤ (L3207Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3207Ctx : NLCtx L3207Cert :=
  mkCtx L3207Cert L3207Hlo L3207Hhi L3207Hwlo L3207Hwhi

/-- **The packed terminal accepts `L3207`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3207Term : pCheckTerm L3207W L3207Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3207TermPos : ∀ x ∈ L3207Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3207Ctx) L3207W_le L3207W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3207Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3207Shape pshapes_len)
    L3207Shape hpos hfoldPS L3207Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3207Bank {x : Fin 6 → ℝ} (hx : x ∈ L3207Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3207TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3208 -/

def L3208Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3208Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3208Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3208Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3208Cert : NLICert6 := mkRad2Cert L3208Lo L3208Hi L3208Cq L3208Wq

def L3208W : Fin 6 → PInt := rad2W L3208Cert

theorem L3208W_le : ∀ i, (L3208Cert.wq i).toQ ≤ (L3208W i).toQ := rad2W_le _

theorem L3208W_nonneg : ∀ i, 0 ≤ (L3208Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3208Wq i).toQ := by fin_cases i <;> norm_num [L3208Wq, QR.toQ]
  exact h

theorem L3208Shape : L3208Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3208Hlo : ∀ i, ((L3208Lo i).toQ : ℝ) ≤ ((L3208Cq i).toQ : ℝ) := by
  intro i
  have h : (L3208Lo i).toQ ≤ (L3208Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3208Hhi : ∀ i, ((L3208Cq i).toQ : ℝ) ≤ ((L3208Hi i).toQ : ℝ) := by
  intro i
  have h : (L3208Cq i).toQ ≤ (L3208Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3208Hwlo : ∀ i, ((L3208Cq i).toQ : ℝ) - ((L3208Lo i).toQ : ℝ) ≤ ((L3208Wq i).toQ : ℝ) := by
  intro i
  have h : (L3208Cq i).toQ - (L3208Lo i).toQ ≤ (L3208Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3208Hwhi : ∀ i, ((L3208Hi i).toQ : ℝ) - ((L3208Cq i).toQ : ℝ) ≤ ((L3208Wq i).toQ : ℝ) := by
  intro i
  have h : (L3208Hi i).toQ - (L3208Cq i).toQ ≤ (L3208Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3208Ctx : NLCtx L3208Cert :=
  mkCtx L3208Cert L3208Hlo L3208Hhi L3208Hwlo L3208Hwhi

/-- **The packed terminal accepts `L3208`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3208Term : pCheckTerm L3208W L3208Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3208TermPos : ∀ x ∈ L3208Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3208Ctx) L3208W_le L3208W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3208Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3208Shape pshapes_len)
    L3208Shape hpos hfoldPS L3208Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3208Bank {x : Fin 6 → ℝ} (hx : x ∈ L3208Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3208TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3209 -/

def L3209Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3209Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3209Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3209Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3209Cert : NLICert6 := mkRad2Cert L3209Lo L3209Hi L3209Cq L3209Wq

def L3209W : Fin 6 → PInt := rad2W L3209Cert

theorem L3209W_le : ∀ i, (L3209Cert.wq i).toQ ≤ (L3209W i).toQ := rad2W_le _

theorem L3209W_nonneg : ∀ i, 0 ≤ (L3209Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3209Wq i).toQ := by fin_cases i <;> norm_num [L3209Wq, QR.toQ]
  exact h

theorem L3209Shape : L3209Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3209Hlo : ∀ i, ((L3209Lo i).toQ : ℝ) ≤ ((L3209Cq i).toQ : ℝ) := by
  intro i
  have h : (L3209Lo i).toQ ≤ (L3209Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3209Hhi : ∀ i, ((L3209Cq i).toQ : ℝ) ≤ ((L3209Hi i).toQ : ℝ) := by
  intro i
  have h : (L3209Cq i).toQ ≤ (L3209Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3209Hwlo : ∀ i, ((L3209Cq i).toQ : ℝ) - ((L3209Lo i).toQ : ℝ) ≤ ((L3209Wq i).toQ : ℝ) := by
  intro i
  have h : (L3209Cq i).toQ - (L3209Lo i).toQ ≤ (L3209Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3209Hwhi : ∀ i, ((L3209Hi i).toQ : ℝ) - ((L3209Cq i).toQ : ℝ) ≤ ((L3209Wq i).toQ : ℝ) := by
  intro i
  have h : (L3209Hi i).toQ - (L3209Cq i).toQ ≤ (L3209Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3209Ctx : NLCtx L3209Cert :=
  mkCtx L3209Cert L3209Hlo L3209Hhi L3209Hwlo L3209Hwhi

/-- **The packed terminal accepts `L3209`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3209Term : pCheckTerm L3209W L3209Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3209TermPos : ∀ x ∈ L3209Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3209Ctx) L3209W_le L3209W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3209Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3209Shape pshapes_len)
    L3209Shape hpos hfoldPS L3209Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3209Bank {x : Fin 6 → ℝ} (hx : x ∈ L3209Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3209TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3210 -/

def L3210Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3210Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3210Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3210Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3210Cert : NLICert6 := mkRad2Cert L3210Lo L3210Hi L3210Cq L3210Wq

def L3210W : Fin 6 → PInt := rad2W L3210Cert

theorem L3210W_le : ∀ i, (L3210Cert.wq i).toQ ≤ (L3210W i).toQ := rad2W_le _

theorem L3210W_nonneg : ∀ i, 0 ≤ (L3210Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3210Wq i).toQ := by fin_cases i <;> norm_num [L3210Wq, QR.toQ]
  exact h

theorem L3210Shape : L3210Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3210Hlo : ∀ i, ((L3210Lo i).toQ : ℝ) ≤ ((L3210Cq i).toQ : ℝ) := by
  intro i
  have h : (L3210Lo i).toQ ≤ (L3210Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3210Hhi : ∀ i, ((L3210Cq i).toQ : ℝ) ≤ ((L3210Hi i).toQ : ℝ) := by
  intro i
  have h : (L3210Cq i).toQ ≤ (L3210Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3210Hwlo : ∀ i, ((L3210Cq i).toQ : ℝ) - ((L3210Lo i).toQ : ℝ) ≤ ((L3210Wq i).toQ : ℝ) := by
  intro i
  have h : (L3210Cq i).toQ - (L3210Lo i).toQ ≤ (L3210Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3210Hwhi : ∀ i, ((L3210Hi i).toQ : ℝ) - ((L3210Cq i).toQ : ℝ) ≤ ((L3210Wq i).toQ : ℝ) := by
  intro i
  have h : (L3210Hi i).toQ - (L3210Cq i).toQ ≤ (L3210Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3210Ctx : NLCtx L3210Cert :=
  mkCtx L3210Cert L3210Hlo L3210Hhi L3210Hwlo L3210Hwhi

/-- **The packed terminal accepts `L3210`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3210Term : pCheckTerm L3210W L3210Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3210TermPos : ∀ x ∈ L3210Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3210Ctx) L3210W_le L3210W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3210Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3210Shape pshapes_len)
    L3210Shape hpos hfoldPS L3210Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3210Bank {x : Fin 6 → ℝ} (hx : x ∈ L3210Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3210TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3211 -/

def L3211Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3211Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3211Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3211Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3211Cert : NLICert6 := mkRad2Cert L3211Lo L3211Hi L3211Cq L3211Wq

def L3211W : Fin 6 → PInt := rad2W L3211Cert

theorem L3211W_le : ∀ i, (L3211Cert.wq i).toQ ≤ (L3211W i).toQ := rad2W_le _

theorem L3211W_nonneg : ∀ i, 0 ≤ (L3211Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3211Wq i).toQ := by fin_cases i <;> norm_num [L3211Wq, QR.toQ]
  exact h

theorem L3211Shape : L3211Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3211Hlo : ∀ i, ((L3211Lo i).toQ : ℝ) ≤ ((L3211Cq i).toQ : ℝ) := by
  intro i
  have h : (L3211Lo i).toQ ≤ (L3211Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3211Hhi : ∀ i, ((L3211Cq i).toQ : ℝ) ≤ ((L3211Hi i).toQ : ℝ) := by
  intro i
  have h : (L3211Cq i).toQ ≤ (L3211Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3211Hwlo : ∀ i, ((L3211Cq i).toQ : ℝ) - ((L3211Lo i).toQ : ℝ) ≤ ((L3211Wq i).toQ : ℝ) := by
  intro i
  have h : (L3211Cq i).toQ - (L3211Lo i).toQ ≤ (L3211Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3211Hwhi : ∀ i, ((L3211Hi i).toQ : ℝ) - ((L3211Cq i).toQ : ℝ) ≤ ((L3211Wq i).toQ : ℝ) := by
  intro i
  have h : (L3211Hi i).toQ - (L3211Cq i).toQ ≤ (L3211Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3211Ctx : NLCtx L3211Cert :=
  mkCtx L3211Cert L3211Hlo L3211Hhi L3211Hwlo L3211Hwhi

/-- **The packed terminal accepts `L3211`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3211Term : pCheckTerm L3211W L3211Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3211TermPos : ∀ x ∈ L3211Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3211Ctx) L3211W_le L3211W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3211Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3211Shape pshapes_len)
    L3211Shape hpos hfoldPS L3211Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3211Bank {x : Fin 6 → ℝ} (hx : x ∈ L3211Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3211TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3212 -/

def L3212Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3212Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3212Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3212Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3212Cert : NLICert6 := mkRad2Cert L3212Lo L3212Hi L3212Cq L3212Wq

def L3212W : Fin 6 → PInt := rad2W L3212Cert

theorem L3212W_le : ∀ i, (L3212Cert.wq i).toQ ≤ (L3212W i).toQ := rad2W_le _

theorem L3212W_nonneg : ∀ i, 0 ≤ (L3212Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3212Wq i).toQ := by fin_cases i <;> norm_num [L3212Wq, QR.toQ]
  exact h

theorem L3212Shape : L3212Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3212Hlo : ∀ i, ((L3212Lo i).toQ : ℝ) ≤ ((L3212Cq i).toQ : ℝ) := by
  intro i
  have h : (L3212Lo i).toQ ≤ (L3212Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3212Hhi : ∀ i, ((L3212Cq i).toQ : ℝ) ≤ ((L3212Hi i).toQ : ℝ) := by
  intro i
  have h : (L3212Cq i).toQ ≤ (L3212Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3212Hwlo : ∀ i, ((L3212Cq i).toQ : ℝ) - ((L3212Lo i).toQ : ℝ) ≤ ((L3212Wq i).toQ : ℝ) := by
  intro i
  have h : (L3212Cq i).toQ - (L3212Lo i).toQ ≤ (L3212Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3212Hwhi : ∀ i, ((L3212Hi i).toQ : ℝ) - ((L3212Cq i).toQ : ℝ) ≤ ((L3212Wq i).toQ : ℝ) := by
  intro i
  have h : (L3212Hi i).toQ - (L3212Cq i).toQ ≤ (L3212Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3212Ctx : NLCtx L3212Cert :=
  mkCtx L3212Cert L3212Hlo L3212Hhi L3212Hwlo L3212Hwhi

/-- **The packed terminal accepts `L3212`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3212Term : pCheckTerm L3212W L3212Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3212TermPos : ∀ x ∈ L3212Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3212Ctx) L3212W_le L3212W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3212Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3212Shape pshapes_len)
    L3212Shape hpos hfoldPS L3212Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3212Bank {x : Fin 6 → ℝ} (hx : x ∈ L3212Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3212TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3213 -/

def L3213Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3213Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3213Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3213Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3213Cert : NLICert6 := mkRad2Cert L3213Lo L3213Hi L3213Cq L3213Wq

def L3213W : Fin 6 → PInt := rad2W L3213Cert

theorem L3213W_le : ∀ i, (L3213Cert.wq i).toQ ≤ (L3213W i).toQ := rad2W_le _

theorem L3213W_nonneg : ∀ i, 0 ≤ (L3213Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3213Wq i).toQ := by fin_cases i <;> norm_num [L3213Wq, QR.toQ]
  exact h

theorem L3213Shape : L3213Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3213Hlo : ∀ i, ((L3213Lo i).toQ : ℝ) ≤ ((L3213Cq i).toQ : ℝ) := by
  intro i
  have h : (L3213Lo i).toQ ≤ (L3213Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3213Hhi : ∀ i, ((L3213Cq i).toQ : ℝ) ≤ ((L3213Hi i).toQ : ℝ) := by
  intro i
  have h : (L3213Cq i).toQ ≤ (L3213Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3213Hwlo : ∀ i, ((L3213Cq i).toQ : ℝ) - ((L3213Lo i).toQ : ℝ) ≤ ((L3213Wq i).toQ : ℝ) := by
  intro i
  have h : (L3213Cq i).toQ - (L3213Lo i).toQ ≤ (L3213Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3213Hwhi : ∀ i, ((L3213Hi i).toQ : ℝ) - ((L3213Cq i).toQ : ℝ) ≤ ((L3213Wq i).toQ : ℝ) := by
  intro i
  have h : (L3213Hi i).toQ - (L3213Cq i).toQ ≤ (L3213Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3213Ctx : NLCtx L3213Cert :=
  mkCtx L3213Cert L3213Hlo L3213Hhi L3213Hwlo L3213Hwhi

/-- **The packed terminal accepts `L3213`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3213Term : pCheckTerm L3213W L3213Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3213TermPos : ∀ x ∈ L3213Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3213Ctx) L3213W_le L3213W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3213Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3213Shape pshapes_len)
    L3213Shape hpos hfoldPS L3213Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3213Bank {x : Fin 6 → ℝ} (hx : x ∈ L3213Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3213TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3214 -/

def L3214Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3214Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3214Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3214Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3214Cert : NLICert6 := mkRad2Cert L3214Lo L3214Hi L3214Cq L3214Wq

def L3214W : Fin 6 → PInt := rad2W L3214Cert

theorem L3214W_le : ∀ i, (L3214Cert.wq i).toQ ≤ (L3214W i).toQ := rad2W_le _

theorem L3214W_nonneg : ∀ i, 0 ≤ (L3214Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3214Wq i).toQ := by fin_cases i <;> norm_num [L3214Wq, QR.toQ]
  exact h

theorem L3214Shape : L3214Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3214Hlo : ∀ i, ((L3214Lo i).toQ : ℝ) ≤ ((L3214Cq i).toQ : ℝ) := by
  intro i
  have h : (L3214Lo i).toQ ≤ (L3214Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3214Hhi : ∀ i, ((L3214Cq i).toQ : ℝ) ≤ ((L3214Hi i).toQ : ℝ) := by
  intro i
  have h : (L3214Cq i).toQ ≤ (L3214Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3214Hwlo : ∀ i, ((L3214Cq i).toQ : ℝ) - ((L3214Lo i).toQ : ℝ) ≤ ((L3214Wq i).toQ : ℝ) := by
  intro i
  have h : (L3214Cq i).toQ - (L3214Lo i).toQ ≤ (L3214Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3214Hwhi : ∀ i, ((L3214Hi i).toQ : ℝ) - ((L3214Cq i).toQ : ℝ) ≤ ((L3214Wq i).toQ : ℝ) := by
  intro i
  have h : (L3214Hi i).toQ - (L3214Cq i).toQ ≤ (L3214Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3214Ctx : NLCtx L3214Cert :=
  mkCtx L3214Cert L3214Hlo L3214Hhi L3214Hwlo L3214Hwhi

/-- **The packed terminal accepts `L3214`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3214Term : pCheckTerm L3214W L3214Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3214TermPos : ∀ x ∈ L3214Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3214Ctx) L3214W_le L3214W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3214Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3214Shape pshapes_len)
    L3214Shape hpos hfoldPS L3214Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3214Bank {x : Fin 6 → ℝ} (hx : x ∈ L3214Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3214TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3215 -/

def L3215Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3215Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3215Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3215Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3215Cert : NLICert6 := mkRad2Cert L3215Lo L3215Hi L3215Cq L3215Wq

def L3215W : Fin 6 → PInt := rad2W L3215Cert

theorem L3215W_le : ∀ i, (L3215Cert.wq i).toQ ≤ (L3215W i).toQ := rad2W_le _

theorem L3215W_nonneg : ∀ i, 0 ≤ (L3215Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3215Wq i).toQ := by fin_cases i <;> norm_num [L3215Wq, QR.toQ]
  exact h

theorem L3215Shape : L3215Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3215Hlo : ∀ i, ((L3215Lo i).toQ : ℝ) ≤ ((L3215Cq i).toQ : ℝ) := by
  intro i
  have h : (L3215Lo i).toQ ≤ (L3215Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3215Hhi : ∀ i, ((L3215Cq i).toQ : ℝ) ≤ ((L3215Hi i).toQ : ℝ) := by
  intro i
  have h : (L3215Cq i).toQ ≤ (L3215Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3215Hwlo : ∀ i, ((L3215Cq i).toQ : ℝ) - ((L3215Lo i).toQ : ℝ) ≤ ((L3215Wq i).toQ : ℝ) := by
  intro i
  have h : (L3215Cq i).toQ - (L3215Lo i).toQ ≤ (L3215Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3215Hwhi : ∀ i, ((L3215Hi i).toQ : ℝ) - ((L3215Cq i).toQ : ℝ) ≤ ((L3215Wq i).toQ : ℝ) := by
  intro i
  have h : (L3215Hi i).toQ - (L3215Cq i).toQ ≤ (L3215Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3215Ctx : NLCtx L3215Cert :=
  mkCtx L3215Cert L3215Hlo L3215Hhi L3215Hwlo L3215Hwhi

/-- **The packed terminal accepts `L3215`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3215Term : pCheckTerm L3215W L3215Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3215TermPos : ∀ x ∈ L3215Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3215Ctx) L3215W_le L3215W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3215Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3215Shape pshapes_len)
    L3215Shape hpos hfoldPS L3215Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3215Bank {x : Fin 6 → ℝ} (hx : x ∈ L3215Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3215TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
