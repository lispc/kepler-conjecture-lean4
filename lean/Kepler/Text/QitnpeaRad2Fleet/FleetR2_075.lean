/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_075 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1200 -/

def L1200Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1200Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1200Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1200Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1200Cert : NLICert6 := mkRad2Cert L1200Lo L1200Hi L1200Cq L1200Wq

def L1200W : Fin 6 → PInt := rad2W L1200Cert

theorem L1200W_le : ∀ i, (L1200Cert.wq i).toQ ≤ (L1200W i).toQ := rad2W_le _

theorem L1200W_nonneg : ∀ i, 0 ≤ (L1200Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1200Wq i).toQ := by fin_cases i <;> norm_num [L1200Wq, QR.toQ]
  exact h

theorem L1200Shape : L1200Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1200Hlo : ∀ i, ((L1200Lo i).toQ : ℝ) ≤ ((L1200Cq i).toQ : ℝ) := by
  intro i
  have h : (L1200Lo i).toQ ≤ (L1200Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1200Hhi : ∀ i, ((L1200Cq i).toQ : ℝ) ≤ ((L1200Hi i).toQ : ℝ) := by
  intro i
  have h : (L1200Cq i).toQ ≤ (L1200Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1200Hwlo : ∀ i, ((L1200Cq i).toQ : ℝ) - ((L1200Lo i).toQ : ℝ) ≤ ((L1200Wq i).toQ : ℝ) := by
  intro i
  have h : (L1200Cq i).toQ - (L1200Lo i).toQ ≤ (L1200Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1200Hwhi : ∀ i, ((L1200Hi i).toQ : ℝ) - ((L1200Cq i).toQ : ℝ) ≤ ((L1200Wq i).toQ : ℝ) := by
  intro i
  have h : (L1200Hi i).toQ - (L1200Cq i).toQ ≤ (L1200Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1200Ctx : NLCtx L1200Cert :=
  mkCtx L1200Cert L1200Hlo L1200Hhi L1200Hwlo L1200Hwhi

/-- **The packed terminal accepts `L1200`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1200Term : pCheckTerm L1200W L1200Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1200TermPos : ∀ x ∈ L1200Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1200Ctx) L1200W_le L1200W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1200Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1200Shape pshapes_len)
    L1200Shape hpos hfoldPS L1200Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1200Bank {x : Fin 6 → ℝ} (hx : x ∈ L1200Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1200TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1201 -/

def L1201Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1201Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1201Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1201Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1201Cert : NLICert6 := mkRad2Cert L1201Lo L1201Hi L1201Cq L1201Wq

def L1201W : Fin 6 → PInt := rad2W L1201Cert

theorem L1201W_le : ∀ i, (L1201Cert.wq i).toQ ≤ (L1201W i).toQ := rad2W_le _

theorem L1201W_nonneg : ∀ i, 0 ≤ (L1201Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1201Wq i).toQ := by fin_cases i <;> norm_num [L1201Wq, QR.toQ]
  exact h

theorem L1201Shape : L1201Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1201Hlo : ∀ i, ((L1201Lo i).toQ : ℝ) ≤ ((L1201Cq i).toQ : ℝ) := by
  intro i
  have h : (L1201Lo i).toQ ≤ (L1201Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1201Hhi : ∀ i, ((L1201Cq i).toQ : ℝ) ≤ ((L1201Hi i).toQ : ℝ) := by
  intro i
  have h : (L1201Cq i).toQ ≤ (L1201Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1201Hwlo : ∀ i, ((L1201Cq i).toQ : ℝ) - ((L1201Lo i).toQ : ℝ) ≤ ((L1201Wq i).toQ : ℝ) := by
  intro i
  have h : (L1201Cq i).toQ - (L1201Lo i).toQ ≤ (L1201Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1201Hwhi : ∀ i, ((L1201Hi i).toQ : ℝ) - ((L1201Cq i).toQ : ℝ) ≤ ((L1201Wq i).toQ : ℝ) := by
  intro i
  have h : (L1201Hi i).toQ - (L1201Cq i).toQ ≤ (L1201Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1201Ctx : NLCtx L1201Cert :=
  mkCtx L1201Cert L1201Hlo L1201Hhi L1201Hwlo L1201Hwhi

/-- **The packed terminal accepts `L1201`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1201Term : pCheckTerm L1201W L1201Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1201TermPos : ∀ x ∈ L1201Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1201Ctx) L1201W_le L1201W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1201Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1201Shape pshapes_len)
    L1201Shape hpos hfoldPS L1201Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1201Bank {x : Fin 6 → ℝ} (hx : x ∈ L1201Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1201TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1202 -/

def L1202Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1202Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1202Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1202Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1202Cert : NLICert6 := mkRad2Cert L1202Lo L1202Hi L1202Cq L1202Wq

def L1202W : Fin 6 → PInt := rad2W L1202Cert

theorem L1202W_le : ∀ i, (L1202Cert.wq i).toQ ≤ (L1202W i).toQ := rad2W_le _

theorem L1202W_nonneg : ∀ i, 0 ≤ (L1202Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1202Wq i).toQ := by fin_cases i <;> norm_num [L1202Wq, QR.toQ]
  exact h

theorem L1202Shape : L1202Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1202Hlo : ∀ i, ((L1202Lo i).toQ : ℝ) ≤ ((L1202Cq i).toQ : ℝ) := by
  intro i
  have h : (L1202Lo i).toQ ≤ (L1202Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1202Hhi : ∀ i, ((L1202Cq i).toQ : ℝ) ≤ ((L1202Hi i).toQ : ℝ) := by
  intro i
  have h : (L1202Cq i).toQ ≤ (L1202Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1202Hwlo : ∀ i, ((L1202Cq i).toQ : ℝ) - ((L1202Lo i).toQ : ℝ) ≤ ((L1202Wq i).toQ : ℝ) := by
  intro i
  have h : (L1202Cq i).toQ - (L1202Lo i).toQ ≤ (L1202Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1202Hwhi : ∀ i, ((L1202Hi i).toQ : ℝ) - ((L1202Cq i).toQ : ℝ) ≤ ((L1202Wq i).toQ : ℝ) := by
  intro i
  have h : (L1202Hi i).toQ - (L1202Cq i).toQ ≤ (L1202Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1202Ctx : NLCtx L1202Cert :=
  mkCtx L1202Cert L1202Hlo L1202Hhi L1202Hwlo L1202Hwhi

/-- **The packed terminal accepts `L1202`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1202Term : pCheckTerm L1202W L1202Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1202TermPos : ∀ x ∈ L1202Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1202Ctx) L1202W_le L1202W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1202Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1202Shape pshapes_len)
    L1202Shape hpos hfoldPS L1202Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1202Bank {x : Fin 6 → ℝ} (hx : x ∈ L1202Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1202TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1203 -/

def L1203Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1203Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1203Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1203Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1203Cert : NLICert6 := mkRad2Cert L1203Lo L1203Hi L1203Cq L1203Wq

def L1203W : Fin 6 → PInt := rad2W L1203Cert

theorem L1203W_le : ∀ i, (L1203Cert.wq i).toQ ≤ (L1203W i).toQ := rad2W_le _

theorem L1203W_nonneg : ∀ i, 0 ≤ (L1203Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1203Wq i).toQ := by fin_cases i <;> norm_num [L1203Wq, QR.toQ]
  exact h

theorem L1203Shape : L1203Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1203Hlo : ∀ i, ((L1203Lo i).toQ : ℝ) ≤ ((L1203Cq i).toQ : ℝ) := by
  intro i
  have h : (L1203Lo i).toQ ≤ (L1203Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1203Hhi : ∀ i, ((L1203Cq i).toQ : ℝ) ≤ ((L1203Hi i).toQ : ℝ) := by
  intro i
  have h : (L1203Cq i).toQ ≤ (L1203Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1203Hwlo : ∀ i, ((L1203Cq i).toQ : ℝ) - ((L1203Lo i).toQ : ℝ) ≤ ((L1203Wq i).toQ : ℝ) := by
  intro i
  have h : (L1203Cq i).toQ - (L1203Lo i).toQ ≤ (L1203Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1203Hwhi : ∀ i, ((L1203Hi i).toQ : ℝ) - ((L1203Cq i).toQ : ℝ) ≤ ((L1203Wq i).toQ : ℝ) := by
  intro i
  have h : (L1203Hi i).toQ - (L1203Cq i).toQ ≤ (L1203Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1203Ctx : NLCtx L1203Cert :=
  mkCtx L1203Cert L1203Hlo L1203Hhi L1203Hwlo L1203Hwhi

/-- **The packed terminal accepts `L1203`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1203Term : pCheckTerm L1203W L1203Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1203TermPos : ∀ x ∈ L1203Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1203Ctx) L1203W_le L1203W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1203Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1203Shape pshapes_len)
    L1203Shape hpos hfoldPS L1203Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1203Bank {x : Fin 6 → ℝ} (hx : x ∈ L1203Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1203TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1204 -/

def L1204Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1204Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1204Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1204Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1204Cert : NLICert6 := mkRad2Cert L1204Lo L1204Hi L1204Cq L1204Wq

def L1204W : Fin 6 → PInt := rad2W L1204Cert

theorem L1204W_le : ∀ i, (L1204Cert.wq i).toQ ≤ (L1204W i).toQ := rad2W_le _

theorem L1204W_nonneg : ∀ i, 0 ≤ (L1204Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1204Wq i).toQ := by fin_cases i <;> norm_num [L1204Wq, QR.toQ]
  exact h

theorem L1204Shape : L1204Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1204Hlo : ∀ i, ((L1204Lo i).toQ : ℝ) ≤ ((L1204Cq i).toQ : ℝ) := by
  intro i
  have h : (L1204Lo i).toQ ≤ (L1204Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1204Hhi : ∀ i, ((L1204Cq i).toQ : ℝ) ≤ ((L1204Hi i).toQ : ℝ) := by
  intro i
  have h : (L1204Cq i).toQ ≤ (L1204Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1204Hwlo : ∀ i, ((L1204Cq i).toQ : ℝ) - ((L1204Lo i).toQ : ℝ) ≤ ((L1204Wq i).toQ : ℝ) := by
  intro i
  have h : (L1204Cq i).toQ - (L1204Lo i).toQ ≤ (L1204Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1204Hwhi : ∀ i, ((L1204Hi i).toQ : ℝ) - ((L1204Cq i).toQ : ℝ) ≤ ((L1204Wq i).toQ : ℝ) := by
  intro i
  have h : (L1204Hi i).toQ - (L1204Cq i).toQ ≤ (L1204Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1204Ctx : NLCtx L1204Cert :=
  mkCtx L1204Cert L1204Hlo L1204Hhi L1204Hwlo L1204Hwhi

/-- **The packed terminal accepts `L1204`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1204Term : pCheckTerm L1204W L1204Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1204TermPos : ∀ x ∈ L1204Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1204Ctx) L1204W_le L1204W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1204Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1204Shape pshapes_len)
    L1204Shape hpos hfoldPS L1204Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1204Bank {x : Fin 6 → ℝ} (hx : x ∈ L1204Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1204TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1205 -/

def L1205Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1205Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1205Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1205Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1205Cert : NLICert6 := mkRad2Cert L1205Lo L1205Hi L1205Cq L1205Wq

def L1205W : Fin 6 → PInt := rad2W L1205Cert

theorem L1205W_le : ∀ i, (L1205Cert.wq i).toQ ≤ (L1205W i).toQ := rad2W_le _

theorem L1205W_nonneg : ∀ i, 0 ≤ (L1205Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1205Wq i).toQ := by fin_cases i <;> norm_num [L1205Wq, QR.toQ]
  exact h

theorem L1205Shape : L1205Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1205Hlo : ∀ i, ((L1205Lo i).toQ : ℝ) ≤ ((L1205Cq i).toQ : ℝ) := by
  intro i
  have h : (L1205Lo i).toQ ≤ (L1205Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1205Hhi : ∀ i, ((L1205Cq i).toQ : ℝ) ≤ ((L1205Hi i).toQ : ℝ) := by
  intro i
  have h : (L1205Cq i).toQ ≤ (L1205Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1205Hwlo : ∀ i, ((L1205Cq i).toQ : ℝ) - ((L1205Lo i).toQ : ℝ) ≤ ((L1205Wq i).toQ : ℝ) := by
  intro i
  have h : (L1205Cq i).toQ - (L1205Lo i).toQ ≤ (L1205Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1205Hwhi : ∀ i, ((L1205Hi i).toQ : ℝ) - ((L1205Cq i).toQ : ℝ) ≤ ((L1205Wq i).toQ : ℝ) := by
  intro i
  have h : (L1205Hi i).toQ - (L1205Cq i).toQ ≤ (L1205Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1205Ctx : NLCtx L1205Cert :=
  mkCtx L1205Cert L1205Hlo L1205Hhi L1205Hwlo L1205Hwhi

/-- **The packed terminal accepts `L1205`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1205Term : pCheckTerm L1205W L1205Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1205TermPos : ∀ x ∈ L1205Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1205Ctx) L1205W_le L1205W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1205Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1205Shape pshapes_len)
    L1205Shape hpos hfoldPS L1205Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1205Bank {x : Fin 6 → ℝ} (hx : x ∈ L1205Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1205TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1206 -/

def L1206Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1206Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1206Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1206Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1206Cert : NLICert6 := mkRad2Cert L1206Lo L1206Hi L1206Cq L1206Wq

def L1206W : Fin 6 → PInt := rad2W L1206Cert

theorem L1206W_le : ∀ i, (L1206Cert.wq i).toQ ≤ (L1206W i).toQ := rad2W_le _

theorem L1206W_nonneg : ∀ i, 0 ≤ (L1206Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1206Wq i).toQ := by fin_cases i <;> norm_num [L1206Wq, QR.toQ]
  exact h

theorem L1206Shape : L1206Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1206Hlo : ∀ i, ((L1206Lo i).toQ : ℝ) ≤ ((L1206Cq i).toQ : ℝ) := by
  intro i
  have h : (L1206Lo i).toQ ≤ (L1206Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1206Hhi : ∀ i, ((L1206Cq i).toQ : ℝ) ≤ ((L1206Hi i).toQ : ℝ) := by
  intro i
  have h : (L1206Cq i).toQ ≤ (L1206Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1206Hwlo : ∀ i, ((L1206Cq i).toQ : ℝ) - ((L1206Lo i).toQ : ℝ) ≤ ((L1206Wq i).toQ : ℝ) := by
  intro i
  have h : (L1206Cq i).toQ - (L1206Lo i).toQ ≤ (L1206Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1206Hwhi : ∀ i, ((L1206Hi i).toQ : ℝ) - ((L1206Cq i).toQ : ℝ) ≤ ((L1206Wq i).toQ : ℝ) := by
  intro i
  have h : (L1206Hi i).toQ - (L1206Cq i).toQ ≤ (L1206Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1206Ctx : NLCtx L1206Cert :=
  mkCtx L1206Cert L1206Hlo L1206Hhi L1206Hwlo L1206Hwhi

/-- **The packed terminal accepts `L1206`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1206Term : pCheckTerm L1206W L1206Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1206TermPos : ∀ x ∈ L1206Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1206Ctx) L1206W_le L1206W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1206Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1206Shape pshapes_len)
    L1206Shape hpos hfoldPS L1206Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1206Bank {x : Fin 6 → ℝ} (hx : x ∈ L1206Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1206TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1207 -/

def L1207Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1207Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1207Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1207Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1207Cert : NLICert6 := mkRad2Cert L1207Lo L1207Hi L1207Cq L1207Wq

def L1207W : Fin 6 → PInt := rad2W L1207Cert

theorem L1207W_le : ∀ i, (L1207Cert.wq i).toQ ≤ (L1207W i).toQ := rad2W_le _

theorem L1207W_nonneg : ∀ i, 0 ≤ (L1207Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1207Wq i).toQ := by fin_cases i <;> norm_num [L1207Wq, QR.toQ]
  exact h

theorem L1207Shape : L1207Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1207Hlo : ∀ i, ((L1207Lo i).toQ : ℝ) ≤ ((L1207Cq i).toQ : ℝ) := by
  intro i
  have h : (L1207Lo i).toQ ≤ (L1207Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1207Hhi : ∀ i, ((L1207Cq i).toQ : ℝ) ≤ ((L1207Hi i).toQ : ℝ) := by
  intro i
  have h : (L1207Cq i).toQ ≤ (L1207Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1207Hwlo : ∀ i, ((L1207Cq i).toQ : ℝ) - ((L1207Lo i).toQ : ℝ) ≤ ((L1207Wq i).toQ : ℝ) := by
  intro i
  have h : (L1207Cq i).toQ - (L1207Lo i).toQ ≤ (L1207Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1207Hwhi : ∀ i, ((L1207Hi i).toQ : ℝ) - ((L1207Cq i).toQ : ℝ) ≤ ((L1207Wq i).toQ : ℝ) := by
  intro i
  have h : (L1207Hi i).toQ - (L1207Cq i).toQ ≤ (L1207Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1207Ctx : NLCtx L1207Cert :=
  mkCtx L1207Cert L1207Hlo L1207Hhi L1207Hwlo L1207Hwhi

/-- **The packed terminal accepts `L1207`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1207Term : pCheckTerm L1207W L1207Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1207TermPos : ∀ x ∈ L1207Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1207Ctx) L1207W_le L1207W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1207Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1207Shape pshapes_len)
    L1207Shape hpos hfoldPS L1207Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1207Bank {x : Fin 6 → ℝ} (hx : x ∈ L1207Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1207TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1208 -/

def L1208Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1208Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1208Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1208Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1208Cert : NLICert6 := mkRad2Cert L1208Lo L1208Hi L1208Cq L1208Wq

def L1208W : Fin 6 → PInt := rad2W L1208Cert

theorem L1208W_le : ∀ i, (L1208Cert.wq i).toQ ≤ (L1208W i).toQ := rad2W_le _

theorem L1208W_nonneg : ∀ i, 0 ≤ (L1208Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1208Wq i).toQ := by fin_cases i <;> norm_num [L1208Wq, QR.toQ]
  exact h

theorem L1208Shape : L1208Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1208Hlo : ∀ i, ((L1208Lo i).toQ : ℝ) ≤ ((L1208Cq i).toQ : ℝ) := by
  intro i
  have h : (L1208Lo i).toQ ≤ (L1208Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1208Hhi : ∀ i, ((L1208Cq i).toQ : ℝ) ≤ ((L1208Hi i).toQ : ℝ) := by
  intro i
  have h : (L1208Cq i).toQ ≤ (L1208Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1208Hwlo : ∀ i, ((L1208Cq i).toQ : ℝ) - ((L1208Lo i).toQ : ℝ) ≤ ((L1208Wq i).toQ : ℝ) := by
  intro i
  have h : (L1208Cq i).toQ - (L1208Lo i).toQ ≤ (L1208Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1208Hwhi : ∀ i, ((L1208Hi i).toQ : ℝ) - ((L1208Cq i).toQ : ℝ) ≤ ((L1208Wq i).toQ : ℝ) := by
  intro i
  have h : (L1208Hi i).toQ - (L1208Cq i).toQ ≤ (L1208Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1208Ctx : NLCtx L1208Cert :=
  mkCtx L1208Cert L1208Hlo L1208Hhi L1208Hwlo L1208Hwhi

/-- **The packed terminal accepts `L1208`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1208Term : pCheckTerm L1208W L1208Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1208TermPos : ∀ x ∈ L1208Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1208Ctx) L1208W_le L1208W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1208Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1208Shape pshapes_len)
    L1208Shape hpos hfoldPS L1208Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1208Bank {x : Fin 6 → ℝ} (hx : x ∈ L1208Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1208TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1209 -/

def L1209Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1209Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1209Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1209Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1209Cert : NLICert6 := mkRad2Cert L1209Lo L1209Hi L1209Cq L1209Wq

def L1209W : Fin 6 → PInt := rad2W L1209Cert

theorem L1209W_le : ∀ i, (L1209Cert.wq i).toQ ≤ (L1209W i).toQ := rad2W_le _

theorem L1209W_nonneg : ∀ i, 0 ≤ (L1209Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1209Wq i).toQ := by fin_cases i <;> norm_num [L1209Wq, QR.toQ]
  exact h

theorem L1209Shape : L1209Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1209Hlo : ∀ i, ((L1209Lo i).toQ : ℝ) ≤ ((L1209Cq i).toQ : ℝ) := by
  intro i
  have h : (L1209Lo i).toQ ≤ (L1209Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1209Hhi : ∀ i, ((L1209Cq i).toQ : ℝ) ≤ ((L1209Hi i).toQ : ℝ) := by
  intro i
  have h : (L1209Cq i).toQ ≤ (L1209Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1209Hwlo : ∀ i, ((L1209Cq i).toQ : ℝ) - ((L1209Lo i).toQ : ℝ) ≤ ((L1209Wq i).toQ : ℝ) := by
  intro i
  have h : (L1209Cq i).toQ - (L1209Lo i).toQ ≤ (L1209Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1209Hwhi : ∀ i, ((L1209Hi i).toQ : ℝ) - ((L1209Cq i).toQ : ℝ) ≤ ((L1209Wq i).toQ : ℝ) := by
  intro i
  have h : (L1209Hi i).toQ - (L1209Cq i).toQ ≤ (L1209Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1209Ctx : NLCtx L1209Cert :=
  mkCtx L1209Cert L1209Hlo L1209Hhi L1209Hwlo L1209Hwhi

/-- **The packed terminal accepts `L1209`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1209Term : pCheckTerm L1209W L1209Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1209TermPos : ∀ x ∈ L1209Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1209Ctx) L1209W_le L1209W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1209Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1209Shape pshapes_len)
    L1209Shape hpos hfoldPS L1209Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1209Bank {x : Fin 6 → ℝ} (hx : x ∈ L1209Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1209TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1210 -/

def L1210Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1210Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1210Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1210Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1210Cert : NLICert6 := mkRad2Cert L1210Lo L1210Hi L1210Cq L1210Wq

def L1210W : Fin 6 → PInt := rad2W L1210Cert

theorem L1210W_le : ∀ i, (L1210Cert.wq i).toQ ≤ (L1210W i).toQ := rad2W_le _

theorem L1210W_nonneg : ∀ i, 0 ≤ (L1210Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1210Wq i).toQ := by fin_cases i <;> norm_num [L1210Wq, QR.toQ]
  exact h

theorem L1210Shape : L1210Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1210Hlo : ∀ i, ((L1210Lo i).toQ : ℝ) ≤ ((L1210Cq i).toQ : ℝ) := by
  intro i
  have h : (L1210Lo i).toQ ≤ (L1210Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1210Hhi : ∀ i, ((L1210Cq i).toQ : ℝ) ≤ ((L1210Hi i).toQ : ℝ) := by
  intro i
  have h : (L1210Cq i).toQ ≤ (L1210Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1210Hwlo : ∀ i, ((L1210Cq i).toQ : ℝ) - ((L1210Lo i).toQ : ℝ) ≤ ((L1210Wq i).toQ : ℝ) := by
  intro i
  have h : (L1210Cq i).toQ - (L1210Lo i).toQ ≤ (L1210Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1210Hwhi : ∀ i, ((L1210Hi i).toQ : ℝ) - ((L1210Cq i).toQ : ℝ) ≤ ((L1210Wq i).toQ : ℝ) := by
  intro i
  have h : (L1210Hi i).toQ - (L1210Cq i).toQ ≤ (L1210Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1210Ctx : NLCtx L1210Cert :=
  mkCtx L1210Cert L1210Hlo L1210Hhi L1210Hwlo L1210Hwhi

/-- **The packed terminal accepts `L1210`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1210Term : pCheckTerm L1210W L1210Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1210TermPos : ∀ x ∈ L1210Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1210Ctx) L1210W_le L1210W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1210Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1210Shape pshapes_len)
    L1210Shape hpos hfoldPS L1210Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1210Bank {x : Fin 6 → ℝ} (hx : x ∈ L1210Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1210TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1211 -/

def L1211Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1211Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1211Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1211Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1211Cert : NLICert6 := mkRad2Cert L1211Lo L1211Hi L1211Cq L1211Wq

def L1211W : Fin 6 → PInt := rad2W L1211Cert

theorem L1211W_le : ∀ i, (L1211Cert.wq i).toQ ≤ (L1211W i).toQ := rad2W_le _

theorem L1211W_nonneg : ∀ i, 0 ≤ (L1211Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1211Wq i).toQ := by fin_cases i <;> norm_num [L1211Wq, QR.toQ]
  exact h

theorem L1211Shape : L1211Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1211Hlo : ∀ i, ((L1211Lo i).toQ : ℝ) ≤ ((L1211Cq i).toQ : ℝ) := by
  intro i
  have h : (L1211Lo i).toQ ≤ (L1211Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1211Hhi : ∀ i, ((L1211Cq i).toQ : ℝ) ≤ ((L1211Hi i).toQ : ℝ) := by
  intro i
  have h : (L1211Cq i).toQ ≤ (L1211Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1211Hwlo : ∀ i, ((L1211Cq i).toQ : ℝ) - ((L1211Lo i).toQ : ℝ) ≤ ((L1211Wq i).toQ : ℝ) := by
  intro i
  have h : (L1211Cq i).toQ - (L1211Lo i).toQ ≤ (L1211Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1211Hwhi : ∀ i, ((L1211Hi i).toQ : ℝ) - ((L1211Cq i).toQ : ℝ) ≤ ((L1211Wq i).toQ : ℝ) := by
  intro i
  have h : (L1211Hi i).toQ - (L1211Cq i).toQ ≤ (L1211Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1211Ctx : NLCtx L1211Cert :=
  mkCtx L1211Cert L1211Hlo L1211Hhi L1211Hwlo L1211Hwhi

/-- **The packed terminal accepts `L1211`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1211Term : pCheckTerm L1211W L1211Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1211TermPos : ∀ x ∈ L1211Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1211Ctx) L1211W_le L1211W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1211Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1211Shape pshapes_len)
    L1211Shape hpos hfoldPS L1211Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1211Bank {x : Fin 6 → ℝ} (hx : x ∈ L1211Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1211TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1212 -/

def L1212Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1212Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1212Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1212Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1212Cert : NLICert6 := mkRad2Cert L1212Lo L1212Hi L1212Cq L1212Wq

def L1212W : Fin 6 → PInt := rad2W L1212Cert

theorem L1212W_le : ∀ i, (L1212Cert.wq i).toQ ≤ (L1212W i).toQ := rad2W_le _

theorem L1212W_nonneg : ∀ i, 0 ≤ (L1212Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1212Wq i).toQ := by fin_cases i <;> norm_num [L1212Wq, QR.toQ]
  exact h

theorem L1212Shape : L1212Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1212Hlo : ∀ i, ((L1212Lo i).toQ : ℝ) ≤ ((L1212Cq i).toQ : ℝ) := by
  intro i
  have h : (L1212Lo i).toQ ≤ (L1212Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1212Hhi : ∀ i, ((L1212Cq i).toQ : ℝ) ≤ ((L1212Hi i).toQ : ℝ) := by
  intro i
  have h : (L1212Cq i).toQ ≤ (L1212Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1212Hwlo : ∀ i, ((L1212Cq i).toQ : ℝ) - ((L1212Lo i).toQ : ℝ) ≤ ((L1212Wq i).toQ : ℝ) := by
  intro i
  have h : (L1212Cq i).toQ - (L1212Lo i).toQ ≤ (L1212Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1212Hwhi : ∀ i, ((L1212Hi i).toQ : ℝ) - ((L1212Cq i).toQ : ℝ) ≤ ((L1212Wq i).toQ : ℝ) := by
  intro i
  have h : (L1212Hi i).toQ - (L1212Cq i).toQ ≤ (L1212Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1212Ctx : NLCtx L1212Cert :=
  mkCtx L1212Cert L1212Hlo L1212Hhi L1212Hwlo L1212Hwhi

/-- **The packed terminal accepts `L1212`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1212Term : pCheckTerm L1212W L1212Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1212TermPos : ∀ x ∈ L1212Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1212Ctx) L1212W_le L1212W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1212Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1212Shape pshapes_len)
    L1212Shape hpos hfoldPS L1212Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1212Bank {x : Fin 6 → ℝ} (hx : x ∈ L1212Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1212TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1213 -/

def L1213Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1213Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1213Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1213Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1213Cert : NLICert6 := mkRad2Cert L1213Lo L1213Hi L1213Cq L1213Wq

def L1213W : Fin 6 → PInt := rad2W L1213Cert

theorem L1213W_le : ∀ i, (L1213Cert.wq i).toQ ≤ (L1213W i).toQ := rad2W_le _

theorem L1213W_nonneg : ∀ i, 0 ≤ (L1213Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1213Wq i).toQ := by fin_cases i <;> norm_num [L1213Wq, QR.toQ]
  exact h

theorem L1213Shape : L1213Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1213Hlo : ∀ i, ((L1213Lo i).toQ : ℝ) ≤ ((L1213Cq i).toQ : ℝ) := by
  intro i
  have h : (L1213Lo i).toQ ≤ (L1213Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1213Hhi : ∀ i, ((L1213Cq i).toQ : ℝ) ≤ ((L1213Hi i).toQ : ℝ) := by
  intro i
  have h : (L1213Cq i).toQ ≤ (L1213Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1213Hwlo : ∀ i, ((L1213Cq i).toQ : ℝ) - ((L1213Lo i).toQ : ℝ) ≤ ((L1213Wq i).toQ : ℝ) := by
  intro i
  have h : (L1213Cq i).toQ - (L1213Lo i).toQ ≤ (L1213Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1213Hwhi : ∀ i, ((L1213Hi i).toQ : ℝ) - ((L1213Cq i).toQ : ℝ) ≤ ((L1213Wq i).toQ : ℝ) := by
  intro i
  have h : (L1213Hi i).toQ - (L1213Cq i).toQ ≤ (L1213Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1213Ctx : NLCtx L1213Cert :=
  mkCtx L1213Cert L1213Hlo L1213Hhi L1213Hwlo L1213Hwhi

/-- **The packed terminal accepts `L1213`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1213Term : pCheckTerm L1213W L1213Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1213TermPos : ∀ x ∈ L1213Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1213Ctx) L1213W_le L1213W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1213Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1213Shape pshapes_len)
    L1213Shape hpos hfoldPS L1213Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1213Bank {x : Fin 6 → ℝ} (hx : x ∈ L1213Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1213TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1214 -/

def L1214Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1214Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1214Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1214Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1214Cert : NLICert6 := mkRad2Cert L1214Lo L1214Hi L1214Cq L1214Wq

def L1214W : Fin 6 → PInt := rad2W L1214Cert

theorem L1214W_le : ∀ i, (L1214Cert.wq i).toQ ≤ (L1214W i).toQ := rad2W_le _

theorem L1214W_nonneg : ∀ i, 0 ≤ (L1214Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1214Wq i).toQ := by fin_cases i <;> norm_num [L1214Wq, QR.toQ]
  exact h

theorem L1214Shape : L1214Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1214Hlo : ∀ i, ((L1214Lo i).toQ : ℝ) ≤ ((L1214Cq i).toQ : ℝ) := by
  intro i
  have h : (L1214Lo i).toQ ≤ (L1214Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1214Hhi : ∀ i, ((L1214Cq i).toQ : ℝ) ≤ ((L1214Hi i).toQ : ℝ) := by
  intro i
  have h : (L1214Cq i).toQ ≤ (L1214Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1214Hwlo : ∀ i, ((L1214Cq i).toQ : ℝ) - ((L1214Lo i).toQ : ℝ) ≤ ((L1214Wq i).toQ : ℝ) := by
  intro i
  have h : (L1214Cq i).toQ - (L1214Lo i).toQ ≤ (L1214Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1214Hwhi : ∀ i, ((L1214Hi i).toQ : ℝ) - ((L1214Cq i).toQ : ℝ) ≤ ((L1214Wq i).toQ : ℝ) := by
  intro i
  have h : (L1214Hi i).toQ - (L1214Cq i).toQ ≤ (L1214Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1214Ctx : NLCtx L1214Cert :=
  mkCtx L1214Cert L1214Hlo L1214Hhi L1214Hwlo L1214Hwhi

/-- **The packed terminal accepts `L1214`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1214Term : pCheckTerm L1214W L1214Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1214TermPos : ∀ x ∈ L1214Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1214Ctx) L1214W_le L1214W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1214Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1214Shape pshapes_len)
    L1214Shape hpos hfoldPS L1214Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1214Bank {x : Fin 6 → ℝ} (hx : x ∈ L1214Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1214TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1215 -/

def L1215Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1215Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1215Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1215Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1215Cert : NLICert6 := mkRad2Cert L1215Lo L1215Hi L1215Cq L1215Wq

def L1215W : Fin 6 → PInt := rad2W L1215Cert

theorem L1215W_le : ∀ i, (L1215Cert.wq i).toQ ≤ (L1215W i).toQ := rad2W_le _

theorem L1215W_nonneg : ∀ i, 0 ≤ (L1215Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1215Wq i).toQ := by fin_cases i <;> norm_num [L1215Wq, QR.toQ]
  exact h

theorem L1215Shape : L1215Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1215Hlo : ∀ i, ((L1215Lo i).toQ : ℝ) ≤ ((L1215Cq i).toQ : ℝ) := by
  intro i
  have h : (L1215Lo i).toQ ≤ (L1215Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1215Hhi : ∀ i, ((L1215Cq i).toQ : ℝ) ≤ ((L1215Hi i).toQ : ℝ) := by
  intro i
  have h : (L1215Cq i).toQ ≤ (L1215Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1215Hwlo : ∀ i, ((L1215Cq i).toQ : ℝ) - ((L1215Lo i).toQ : ℝ) ≤ ((L1215Wq i).toQ : ℝ) := by
  intro i
  have h : (L1215Cq i).toQ - (L1215Lo i).toQ ≤ (L1215Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1215Hwhi : ∀ i, ((L1215Hi i).toQ : ℝ) - ((L1215Cq i).toQ : ℝ) ≤ ((L1215Wq i).toQ : ℝ) := by
  intro i
  have h : (L1215Hi i).toQ - (L1215Cq i).toQ ≤ (L1215Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1215Ctx : NLCtx L1215Cert :=
  mkCtx L1215Cert L1215Hlo L1215Hhi L1215Hwlo L1215Hwhi

/-- **The packed terminal accepts `L1215`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1215Term : pCheckTerm L1215W L1215Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1215TermPos : ∀ x ∈ L1215Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1215Ctx) L1215W_le L1215W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1215Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1215Shape pshapes_len)
    L1215Shape hpos hfoldPS L1215Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1215Bank {x : Fin 6 → ℝ} (hx : x ∈ L1215Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1215TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
