/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_189 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3024 -/

def L3024Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3024Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3024Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3024Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3024Cert : NLICert6 := mkRad2Cert L3024Lo L3024Hi L3024Cq L3024Wq

def L3024W : Fin 6 → PInt := rad2W L3024Cert

theorem L3024W_le : ∀ i, (L3024Cert.wq i).toQ ≤ (L3024W i).toQ := rad2W_le _

theorem L3024W_nonneg : ∀ i, 0 ≤ (L3024Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3024Wq i).toQ := by fin_cases i <;> norm_num [L3024Wq, QR.toQ]
  exact h

theorem L3024Shape : L3024Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3024Hlo : ∀ i, ((L3024Lo i).toQ : ℝ) ≤ ((L3024Cq i).toQ : ℝ) := by
  intro i
  have h : (L3024Lo i).toQ ≤ (L3024Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3024Hhi : ∀ i, ((L3024Cq i).toQ : ℝ) ≤ ((L3024Hi i).toQ : ℝ) := by
  intro i
  have h : (L3024Cq i).toQ ≤ (L3024Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3024Hwlo : ∀ i, ((L3024Cq i).toQ : ℝ) - ((L3024Lo i).toQ : ℝ) ≤ ((L3024Wq i).toQ : ℝ) := by
  intro i
  have h : (L3024Cq i).toQ - (L3024Lo i).toQ ≤ (L3024Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3024Hwhi : ∀ i, ((L3024Hi i).toQ : ℝ) - ((L3024Cq i).toQ : ℝ) ≤ ((L3024Wq i).toQ : ℝ) := by
  intro i
  have h : (L3024Hi i).toQ - (L3024Cq i).toQ ≤ (L3024Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3024Ctx : NLCtx L3024Cert :=
  mkCtx L3024Cert L3024Hlo L3024Hhi L3024Hwlo L3024Hwhi

/-- **The packed terminal accepts `L3024`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3024Term : pCheckTerm L3024W L3024Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3024TermPos : ∀ x ∈ L3024Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3024Ctx) L3024W_le L3024W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3024Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3024Shape pshapes_len)
    L3024Shape hpos hfoldPS L3024Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3024Bank {x : Fin 6 → ℝ} (hx : x ∈ L3024Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3024TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3025 -/

def L3025Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3025Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3025Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3025Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3025Cert : NLICert6 := mkRad2Cert L3025Lo L3025Hi L3025Cq L3025Wq

def L3025W : Fin 6 → PInt := rad2W L3025Cert

theorem L3025W_le : ∀ i, (L3025Cert.wq i).toQ ≤ (L3025W i).toQ := rad2W_le _

theorem L3025W_nonneg : ∀ i, 0 ≤ (L3025Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3025Wq i).toQ := by fin_cases i <;> norm_num [L3025Wq, QR.toQ]
  exact h

theorem L3025Shape : L3025Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3025Hlo : ∀ i, ((L3025Lo i).toQ : ℝ) ≤ ((L3025Cq i).toQ : ℝ) := by
  intro i
  have h : (L3025Lo i).toQ ≤ (L3025Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3025Hhi : ∀ i, ((L3025Cq i).toQ : ℝ) ≤ ((L3025Hi i).toQ : ℝ) := by
  intro i
  have h : (L3025Cq i).toQ ≤ (L3025Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3025Hwlo : ∀ i, ((L3025Cq i).toQ : ℝ) - ((L3025Lo i).toQ : ℝ) ≤ ((L3025Wq i).toQ : ℝ) := by
  intro i
  have h : (L3025Cq i).toQ - (L3025Lo i).toQ ≤ (L3025Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3025Hwhi : ∀ i, ((L3025Hi i).toQ : ℝ) - ((L3025Cq i).toQ : ℝ) ≤ ((L3025Wq i).toQ : ℝ) := by
  intro i
  have h : (L3025Hi i).toQ - (L3025Cq i).toQ ≤ (L3025Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3025Ctx : NLCtx L3025Cert :=
  mkCtx L3025Cert L3025Hlo L3025Hhi L3025Hwlo L3025Hwhi

/-- **The packed terminal accepts `L3025`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3025Term : pCheckTerm L3025W L3025Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3025TermPos : ∀ x ∈ L3025Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3025Ctx) L3025W_le L3025W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3025Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3025Shape pshapes_len)
    L3025Shape hpos hfoldPS L3025Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3025Bank {x : Fin 6 → ℝ} (hx : x ∈ L3025Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3025TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3026 -/

def L3026Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3026Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3026Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3026Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3026Cert : NLICert6 := mkRad2Cert L3026Lo L3026Hi L3026Cq L3026Wq

def L3026W : Fin 6 → PInt := rad2W L3026Cert

theorem L3026W_le : ∀ i, (L3026Cert.wq i).toQ ≤ (L3026W i).toQ := rad2W_le _

theorem L3026W_nonneg : ∀ i, 0 ≤ (L3026Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3026Wq i).toQ := by fin_cases i <;> norm_num [L3026Wq, QR.toQ]
  exact h

theorem L3026Shape : L3026Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3026Hlo : ∀ i, ((L3026Lo i).toQ : ℝ) ≤ ((L3026Cq i).toQ : ℝ) := by
  intro i
  have h : (L3026Lo i).toQ ≤ (L3026Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3026Hhi : ∀ i, ((L3026Cq i).toQ : ℝ) ≤ ((L3026Hi i).toQ : ℝ) := by
  intro i
  have h : (L3026Cq i).toQ ≤ (L3026Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3026Hwlo : ∀ i, ((L3026Cq i).toQ : ℝ) - ((L3026Lo i).toQ : ℝ) ≤ ((L3026Wq i).toQ : ℝ) := by
  intro i
  have h : (L3026Cq i).toQ - (L3026Lo i).toQ ≤ (L3026Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3026Hwhi : ∀ i, ((L3026Hi i).toQ : ℝ) - ((L3026Cq i).toQ : ℝ) ≤ ((L3026Wq i).toQ : ℝ) := by
  intro i
  have h : (L3026Hi i).toQ - (L3026Cq i).toQ ≤ (L3026Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3026Ctx : NLCtx L3026Cert :=
  mkCtx L3026Cert L3026Hlo L3026Hhi L3026Hwlo L3026Hwhi

/-- **The packed terminal accepts `L3026`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3026Term : pCheckTerm L3026W L3026Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3026TermPos : ∀ x ∈ L3026Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3026Ctx) L3026W_le L3026W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3026Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3026Shape pshapes_len)
    L3026Shape hpos hfoldPS L3026Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3026Bank {x : Fin 6 → ℝ} (hx : x ∈ L3026Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3026TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3027 -/

def L3027Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3027Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3027Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L3027Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3027Cert : NLICert6 := mkRad2Cert L3027Lo L3027Hi L3027Cq L3027Wq

def L3027W : Fin 6 → PInt := rad2W L3027Cert

theorem L3027W_le : ∀ i, (L3027Cert.wq i).toQ ≤ (L3027W i).toQ := rad2W_le _

theorem L3027W_nonneg : ∀ i, 0 ≤ (L3027Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3027Wq i).toQ := by fin_cases i <;> norm_num [L3027Wq, QR.toQ]
  exact h

theorem L3027Shape : L3027Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3027Hlo : ∀ i, ((L3027Lo i).toQ : ℝ) ≤ ((L3027Cq i).toQ : ℝ) := by
  intro i
  have h : (L3027Lo i).toQ ≤ (L3027Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3027Hhi : ∀ i, ((L3027Cq i).toQ : ℝ) ≤ ((L3027Hi i).toQ : ℝ) := by
  intro i
  have h : (L3027Cq i).toQ ≤ (L3027Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3027Hwlo : ∀ i, ((L3027Cq i).toQ : ℝ) - ((L3027Lo i).toQ : ℝ) ≤ ((L3027Wq i).toQ : ℝ) := by
  intro i
  have h : (L3027Cq i).toQ - (L3027Lo i).toQ ≤ (L3027Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3027Hwhi : ∀ i, ((L3027Hi i).toQ : ℝ) - ((L3027Cq i).toQ : ℝ) ≤ ((L3027Wq i).toQ : ℝ) := by
  intro i
  have h : (L3027Hi i).toQ - (L3027Cq i).toQ ≤ (L3027Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3027Ctx : NLCtx L3027Cert :=
  mkCtx L3027Cert L3027Hlo L3027Hhi L3027Hwlo L3027Hwhi

/-- **The packed terminal accepts `L3027`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3027Term : pCheckTerm L3027W L3027Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3027TermPos : ∀ x ∈ L3027Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3027Ctx) L3027W_le L3027W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3027Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3027Shape pshapes_len)
    L3027Shape hpos hfoldPS L3027Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3027Bank {x : Fin 6 → ℝ} (hx : x ∈ L3027Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3027TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3028 -/

def L3028Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3028Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3028Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3028Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3028Cert : NLICert6 := mkRad2Cert L3028Lo L3028Hi L3028Cq L3028Wq

def L3028W : Fin 6 → PInt := rad2W L3028Cert

theorem L3028W_le : ∀ i, (L3028Cert.wq i).toQ ≤ (L3028W i).toQ := rad2W_le _

theorem L3028W_nonneg : ∀ i, 0 ≤ (L3028Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3028Wq i).toQ := by fin_cases i <;> norm_num [L3028Wq, QR.toQ]
  exact h

theorem L3028Shape : L3028Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3028Hlo : ∀ i, ((L3028Lo i).toQ : ℝ) ≤ ((L3028Cq i).toQ : ℝ) := by
  intro i
  have h : (L3028Lo i).toQ ≤ (L3028Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3028Hhi : ∀ i, ((L3028Cq i).toQ : ℝ) ≤ ((L3028Hi i).toQ : ℝ) := by
  intro i
  have h : (L3028Cq i).toQ ≤ (L3028Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3028Hwlo : ∀ i, ((L3028Cq i).toQ : ℝ) - ((L3028Lo i).toQ : ℝ) ≤ ((L3028Wq i).toQ : ℝ) := by
  intro i
  have h : (L3028Cq i).toQ - (L3028Lo i).toQ ≤ (L3028Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3028Hwhi : ∀ i, ((L3028Hi i).toQ : ℝ) - ((L3028Cq i).toQ : ℝ) ≤ ((L3028Wq i).toQ : ℝ) := by
  intro i
  have h : (L3028Hi i).toQ - (L3028Cq i).toQ ≤ (L3028Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3028Ctx : NLCtx L3028Cert :=
  mkCtx L3028Cert L3028Hlo L3028Hhi L3028Hwlo L3028Hwhi

/-- **The packed terminal accepts `L3028`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3028Term : pCheckTerm L3028W L3028Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3028TermPos : ∀ x ∈ L3028Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3028Ctx) L3028W_le L3028W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3028Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3028Shape pshapes_len)
    L3028Shape hpos hfoldPS L3028Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3028Bank {x : Fin 6 → ℝ} (hx : x ∈ L3028Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3028TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3029 -/

def L3029Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3029Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3029Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L3029Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3029Cert : NLICert6 := mkRad2Cert L3029Lo L3029Hi L3029Cq L3029Wq

def L3029W : Fin 6 → PInt := rad2W L3029Cert

theorem L3029W_le : ∀ i, (L3029Cert.wq i).toQ ≤ (L3029W i).toQ := rad2W_le _

theorem L3029W_nonneg : ∀ i, 0 ≤ (L3029Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3029Wq i).toQ := by fin_cases i <;> norm_num [L3029Wq, QR.toQ]
  exact h

theorem L3029Shape : L3029Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3029Hlo : ∀ i, ((L3029Lo i).toQ : ℝ) ≤ ((L3029Cq i).toQ : ℝ) := by
  intro i
  have h : (L3029Lo i).toQ ≤ (L3029Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3029Hhi : ∀ i, ((L3029Cq i).toQ : ℝ) ≤ ((L3029Hi i).toQ : ℝ) := by
  intro i
  have h : (L3029Cq i).toQ ≤ (L3029Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3029Hwlo : ∀ i, ((L3029Cq i).toQ : ℝ) - ((L3029Lo i).toQ : ℝ) ≤ ((L3029Wq i).toQ : ℝ) := by
  intro i
  have h : (L3029Cq i).toQ - (L3029Lo i).toQ ≤ (L3029Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3029Hwhi : ∀ i, ((L3029Hi i).toQ : ℝ) - ((L3029Cq i).toQ : ℝ) ≤ ((L3029Wq i).toQ : ℝ) := by
  intro i
  have h : (L3029Hi i).toQ - (L3029Cq i).toQ ≤ (L3029Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3029Ctx : NLCtx L3029Cert :=
  mkCtx L3029Cert L3029Hlo L3029Hhi L3029Hwlo L3029Hwhi

/-- **The packed terminal accepts `L3029`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3029Term : pCheckTerm L3029W L3029Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3029TermPos : ∀ x ∈ L3029Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3029Ctx) L3029W_le L3029W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3029Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3029Shape pshapes_len)
    L3029Shape hpos hfoldPS L3029Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3029Bank {x : Fin 6 → ℝ} (hx : x ∈ L3029Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3029TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3030 -/

def L3030Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3030Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3030Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3030Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3030Cert : NLICert6 := mkRad2Cert L3030Lo L3030Hi L3030Cq L3030Wq

def L3030W : Fin 6 → PInt := rad2W L3030Cert

theorem L3030W_le : ∀ i, (L3030Cert.wq i).toQ ≤ (L3030W i).toQ := rad2W_le _

theorem L3030W_nonneg : ∀ i, 0 ≤ (L3030Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3030Wq i).toQ := by fin_cases i <;> norm_num [L3030Wq, QR.toQ]
  exact h

theorem L3030Shape : L3030Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3030Hlo : ∀ i, ((L3030Lo i).toQ : ℝ) ≤ ((L3030Cq i).toQ : ℝ) := by
  intro i
  have h : (L3030Lo i).toQ ≤ (L3030Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3030Hhi : ∀ i, ((L3030Cq i).toQ : ℝ) ≤ ((L3030Hi i).toQ : ℝ) := by
  intro i
  have h : (L3030Cq i).toQ ≤ (L3030Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3030Hwlo : ∀ i, ((L3030Cq i).toQ : ℝ) - ((L3030Lo i).toQ : ℝ) ≤ ((L3030Wq i).toQ : ℝ) := by
  intro i
  have h : (L3030Cq i).toQ - (L3030Lo i).toQ ≤ (L3030Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3030Hwhi : ∀ i, ((L3030Hi i).toQ : ℝ) - ((L3030Cq i).toQ : ℝ) ≤ ((L3030Wq i).toQ : ℝ) := by
  intro i
  have h : (L3030Hi i).toQ - (L3030Cq i).toQ ≤ (L3030Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3030Ctx : NLCtx L3030Cert :=
  mkCtx L3030Cert L3030Hlo L3030Hhi L3030Hwlo L3030Hwhi

/-- **The packed terminal accepts `L3030`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3030Term : pCheckTerm L3030W L3030Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3030TermPos : ∀ x ∈ L3030Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3030Ctx) L3030W_le L3030W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3030Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3030Shape pshapes_len)
    L3030Shape hpos hfoldPS L3030Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3030Bank {x : Fin 6 → ℝ} (hx : x ∈ L3030Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3030TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3031 -/

def L3031Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3031Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3031Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3031Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3031Cert : NLICert6 := mkRad2Cert L3031Lo L3031Hi L3031Cq L3031Wq

def L3031W : Fin 6 → PInt := rad2W L3031Cert

theorem L3031W_le : ∀ i, (L3031Cert.wq i).toQ ≤ (L3031W i).toQ := rad2W_le _

theorem L3031W_nonneg : ∀ i, 0 ≤ (L3031Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3031Wq i).toQ := by fin_cases i <;> norm_num [L3031Wq, QR.toQ]
  exact h

theorem L3031Shape : L3031Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3031Hlo : ∀ i, ((L3031Lo i).toQ : ℝ) ≤ ((L3031Cq i).toQ : ℝ) := by
  intro i
  have h : (L3031Lo i).toQ ≤ (L3031Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3031Hhi : ∀ i, ((L3031Cq i).toQ : ℝ) ≤ ((L3031Hi i).toQ : ℝ) := by
  intro i
  have h : (L3031Cq i).toQ ≤ (L3031Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3031Hwlo : ∀ i, ((L3031Cq i).toQ : ℝ) - ((L3031Lo i).toQ : ℝ) ≤ ((L3031Wq i).toQ : ℝ) := by
  intro i
  have h : (L3031Cq i).toQ - (L3031Lo i).toQ ≤ (L3031Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3031Hwhi : ∀ i, ((L3031Hi i).toQ : ℝ) - ((L3031Cq i).toQ : ℝ) ≤ ((L3031Wq i).toQ : ℝ) := by
  intro i
  have h : (L3031Hi i).toQ - (L3031Cq i).toQ ≤ (L3031Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3031Ctx : NLCtx L3031Cert :=
  mkCtx L3031Cert L3031Hlo L3031Hhi L3031Hwlo L3031Hwhi

/-- **The packed terminal accepts `L3031`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3031Term : pCheckTerm L3031W L3031Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3031TermPos : ∀ x ∈ L3031Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3031Ctx) L3031W_le L3031W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3031Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3031Shape pshapes_len)
    L3031Shape hpos hfoldPS L3031Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3031Bank {x : Fin 6 → ℝ} (hx : x ∈ L3031Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3031TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3032 -/

def L3032Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3032Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3032Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3032Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3032Cert : NLICert6 := mkRad2Cert L3032Lo L3032Hi L3032Cq L3032Wq

def L3032W : Fin 6 → PInt := rad2W L3032Cert

theorem L3032W_le : ∀ i, (L3032Cert.wq i).toQ ≤ (L3032W i).toQ := rad2W_le _

theorem L3032W_nonneg : ∀ i, 0 ≤ (L3032Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3032Wq i).toQ := by fin_cases i <;> norm_num [L3032Wq, QR.toQ]
  exact h

theorem L3032Shape : L3032Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3032Hlo : ∀ i, ((L3032Lo i).toQ : ℝ) ≤ ((L3032Cq i).toQ : ℝ) := by
  intro i
  have h : (L3032Lo i).toQ ≤ (L3032Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3032Hhi : ∀ i, ((L3032Cq i).toQ : ℝ) ≤ ((L3032Hi i).toQ : ℝ) := by
  intro i
  have h : (L3032Cq i).toQ ≤ (L3032Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3032Hwlo : ∀ i, ((L3032Cq i).toQ : ℝ) - ((L3032Lo i).toQ : ℝ) ≤ ((L3032Wq i).toQ : ℝ) := by
  intro i
  have h : (L3032Cq i).toQ - (L3032Lo i).toQ ≤ (L3032Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3032Hwhi : ∀ i, ((L3032Hi i).toQ : ℝ) - ((L3032Cq i).toQ : ℝ) ≤ ((L3032Wq i).toQ : ℝ) := by
  intro i
  have h : (L3032Hi i).toQ - (L3032Cq i).toQ ≤ (L3032Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3032Ctx : NLCtx L3032Cert :=
  mkCtx L3032Cert L3032Hlo L3032Hhi L3032Hwlo L3032Hwhi

/-- **The packed terminal accepts `L3032`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3032Term : pCheckTerm L3032W L3032Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3032TermPos : ∀ x ∈ L3032Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3032Ctx) L3032W_le L3032W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3032Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3032Shape pshapes_len)
    L3032Shape hpos hfoldPS L3032Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3032Bank {x : Fin 6 → ℝ} (hx : x ∈ L3032Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3032TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3033 -/

def L3033Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3033Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3033Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3033Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3033Cert : NLICert6 := mkRad2Cert L3033Lo L3033Hi L3033Cq L3033Wq

def L3033W : Fin 6 → PInt := rad2W L3033Cert

theorem L3033W_le : ∀ i, (L3033Cert.wq i).toQ ≤ (L3033W i).toQ := rad2W_le _

theorem L3033W_nonneg : ∀ i, 0 ≤ (L3033Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3033Wq i).toQ := by fin_cases i <;> norm_num [L3033Wq, QR.toQ]
  exact h

theorem L3033Shape : L3033Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3033Hlo : ∀ i, ((L3033Lo i).toQ : ℝ) ≤ ((L3033Cq i).toQ : ℝ) := by
  intro i
  have h : (L3033Lo i).toQ ≤ (L3033Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3033Hhi : ∀ i, ((L3033Cq i).toQ : ℝ) ≤ ((L3033Hi i).toQ : ℝ) := by
  intro i
  have h : (L3033Cq i).toQ ≤ (L3033Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3033Hwlo : ∀ i, ((L3033Cq i).toQ : ℝ) - ((L3033Lo i).toQ : ℝ) ≤ ((L3033Wq i).toQ : ℝ) := by
  intro i
  have h : (L3033Cq i).toQ - (L3033Lo i).toQ ≤ (L3033Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3033Hwhi : ∀ i, ((L3033Hi i).toQ : ℝ) - ((L3033Cq i).toQ : ℝ) ≤ ((L3033Wq i).toQ : ℝ) := by
  intro i
  have h : (L3033Hi i).toQ - (L3033Cq i).toQ ≤ (L3033Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3033Ctx : NLCtx L3033Cert :=
  mkCtx L3033Cert L3033Hlo L3033Hhi L3033Hwlo L3033Hwhi

/-- **The packed terminal accepts `L3033`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3033Term : pCheckTerm L3033W L3033Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3033TermPos : ∀ x ∈ L3033Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3033Ctx) L3033W_le L3033W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3033Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3033Shape pshapes_len)
    L3033Shape hpos hfoldPS L3033Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3033Bank {x : Fin 6 → ℝ} (hx : x ∈ L3033Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3033TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3034 -/

def L3034Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3034Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3034Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3034Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3034Cert : NLICert6 := mkRad2Cert L3034Lo L3034Hi L3034Cq L3034Wq

def L3034W : Fin 6 → PInt := rad2W L3034Cert

theorem L3034W_le : ∀ i, (L3034Cert.wq i).toQ ≤ (L3034W i).toQ := rad2W_le _

theorem L3034W_nonneg : ∀ i, 0 ≤ (L3034Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3034Wq i).toQ := by fin_cases i <;> norm_num [L3034Wq, QR.toQ]
  exact h

theorem L3034Shape : L3034Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3034Hlo : ∀ i, ((L3034Lo i).toQ : ℝ) ≤ ((L3034Cq i).toQ : ℝ) := by
  intro i
  have h : (L3034Lo i).toQ ≤ (L3034Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3034Hhi : ∀ i, ((L3034Cq i).toQ : ℝ) ≤ ((L3034Hi i).toQ : ℝ) := by
  intro i
  have h : (L3034Cq i).toQ ≤ (L3034Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3034Hwlo : ∀ i, ((L3034Cq i).toQ : ℝ) - ((L3034Lo i).toQ : ℝ) ≤ ((L3034Wq i).toQ : ℝ) := by
  intro i
  have h : (L3034Cq i).toQ - (L3034Lo i).toQ ≤ (L3034Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3034Hwhi : ∀ i, ((L3034Hi i).toQ : ℝ) - ((L3034Cq i).toQ : ℝ) ≤ ((L3034Wq i).toQ : ℝ) := by
  intro i
  have h : (L3034Hi i).toQ - (L3034Cq i).toQ ≤ (L3034Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3034Ctx : NLCtx L3034Cert :=
  mkCtx L3034Cert L3034Hlo L3034Hhi L3034Hwlo L3034Hwhi

/-- **The packed terminal accepts `L3034`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3034Term : pCheckTerm L3034W L3034Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3034TermPos : ∀ x ∈ L3034Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3034Ctx) L3034W_le L3034W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3034Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3034Shape pshapes_len)
    L3034Shape hpos hfoldPS L3034Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3034Bank {x : Fin 6 → ℝ} (hx : x ∈ L3034Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3034TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3035 -/

def L3035Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3035Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3035Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L3035Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3035Cert : NLICert6 := mkRad2Cert L3035Lo L3035Hi L3035Cq L3035Wq

def L3035W : Fin 6 → PInt := rad2W L3035Cert

theorem L3035W_le : ∀ i, (L3035Cert.wq i).toQ ≤ (L3035W i).toQ := rad2W_le _

theorem L3035W_nonneg : ∀ i, 0 ≤ (L3035Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3035Wq i).toQ := by fin_cases i <;> norm_num [L3035Wq, QR.toQ]
  exact h

theorem L3035Shape : L3035Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3035Hlo : ∀ i, ((L3035Lo i).toQ : ℝ) ≤ ((L3035Cq i).toQ : ℝ) := by
  intro i
  have h : (L3035Lo i).toQ ≤ (L3035Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3035Hhi : ∀ i, ((L3035Cq i).toQ : ℝ) ≤ ((L3035Hi i).toQ : ℝ) := by
  intro i
  have h : (L3035Cq i).toQ ≤ (L3035Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3035Hwlo : ∀ i, ((L3035Cq i).toQ : ℝ) - ((L3035Lo i).toQ : ℝ) ≤ ((L3035Wq i).toQ : ℝ) := by
  intro i
  have h : (L3035Cq i).toQ - (L3035Lo i).toQ ≤ (L3035Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3035Hwhi : ∀ i, ((L3035Hi i).toQ : ℝ) - ((L3035Cq i).toQ : ℝ) ≤ ((L3035Wq i).toQ : ℝ) := by
  intro i
  have h : (L3035Hi i).toQ - (L3035Cq i).toQ ≤ (L3035Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3035Ctx : NLCtx L3035Cert :=
  mkCtx L3035Cert L3035Hlo L3035Hhi L3035Hwlo L3035Hwhi

/-- **The packed terminal accepts `L3035`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3035Term : pCheckTerm L3035W L3035Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3035TermPos : ∀ x ∈ L3035Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3035Ctx) L3035W_le L3035W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3035Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3035Shape pshapes_len)
    L3035Shape hpos hfoldPS L3035Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3035Bank {x : Fin 6 → ℝ} (hx : x ∈ L3035Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3035TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3036 -/

def L3036Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3036Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3036Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3036Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3036Cert : NLICert6 := mkRad2Cert L3036Lo L3036Hi L3036Cq L3036Wq

def L3036W : Fin 6 → PInt := rad2W L3036Cert

theorem L3036W_le : ∀ i, (L3036Cert.wq i).toQ ≤ (L3036W i).toQ := rad2W_le _

theorem L3036W_nonneg : ∀ i, 0 ≤ (L3036Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3036Wq i).toQ := by fin_cases i <;> norm_num [L3036Wq, QR.toQ]
  exact h

theorem L3036Shape : L3036Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3036Hlo : ∀ i, ((L3036Lo i).toQ : ℝ) ≤ ((L3036Cq i).toQ : ℝ) := by
  intro i
  have h : (L3036Lo i).toQ ≤ (L3036Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3036Hhi : ∀ i, ((L3036Cq i).toQ : ℝ) ≤ ((L3036Hi i).toQ : ℝ) := by
  intro i
  have h : (L3036Cq i).toQ ≤ (L3036Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3036Hwlo : ∀ i, ((L3036Cq i).toQ : ℝ) - ((L3036Lo i).toQ : ℝ) ≤ ((L3036Wq i).toQ : ℝ) := by
  intro i
  have h : (L3036Cq i).toQ - (L3036Lo i).toQ ≤ (L3036Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3036Hwhi : ∀ i, ((L3036Hi i).toQ : ℝ) - ((L3036Cq i).toQ : ℝ) ≤ ((L3036Wq i).toQ : ℝ) := by
  intro i
  have h : (L3036Hi i).toQ - (L3036Cq i).toQ ≤ (L3036Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3036Ctx : NLCtx L3036Cert :=
  mkCtx L3036Cert L3036Hlo L3036Hhi L3036Hwlo L3036Hwhi

/-- **The packed terminal accepts `L3036`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3036Term : pCheckTerm L3036W L3036Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3036TermPos : ∀ x ∈ L3036Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3036Ctx) L3036W_le L3036W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3036Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3036Shape pshapes_len)
    L3036Shape hpos hfoldPS L3036Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3036Bank {x : Fin 6 → ℝ} (hx : x ∈ L3036Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3036TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3037 -/

def L3037Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3037Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3037Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3037Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3037Cert : NLICert6 := mkRad2Cert L3037Lo L3037Hi L3037Cq L3037Wq

def L3037W : Fin 6 → PInt := rad2W L3037Cert

theorem L3037W_le : ∀ i, (L3037Cert.wq i).toQ ≤ (L3037W i).toQ := rad2W_le _

theorem L3037W_nonneg : ∀ i, 0 ≤ (L3037Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3037Wq i).toQ := by fin_cases i <;> norm_num [L3037Wq, QR.toQ]
  exact h

theorem L3037Shape : L3037Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3037Hlo : ∀ i, ((L3037Lo i).toQ : ℝ) ≤ ((L3037Cq i).toQ : ℝ) := by
  intro i
  have h : (L3037Lo i).toQ ≤ (L3037Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3037Hhi : ∀ i, ((L3037Cq i).toQ : ℝ) ≤ ((L3037Hi i).toQ : ℝ) := by
  intro i
  have h : (L3037Cq i).toQ ≤ (L3037Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3037Hwlo : ∀ i, ((L3037Cq i).toQ : ℝ) - ((L3037Lo i).toQ : ℝ) ≤ ((L3037Wq i).toQ : ℝ) := by
  intro i
  have h : (L3037Cq i).toQ - (L3037Lo i).toQ ≤ (L3037Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3037Hwhi : ∀ i, ((L3037Hi i).toQ : ℝ) - ((L3037Cq i).toQ : ℝ) ≤ ((L3037Wq i).toQ : ℝ) := by
  intro i
  have h : (L3037Hi i).toQ - (L3037Cq i).toQ ≤ (L3037Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3037Ctx : NLCtx L3037Cert :=
  mkCtx L3037Cert L3037Hlo L3037Hhi L3037Hwlo L3037Hwhi

/-- **The packed terminal accepts `L3037`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3037Term : pCheckTerm L3037W L3037Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3037TermPos : ∀ x ∈ L3037Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3037Ctx) L3037W_le L3037W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3037Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3037Shape pshapes_len)
    L3037Shape hpos hfoldPS L3037Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3037Bank {x : Fin 6 → ℝ} (hx : x ∈ L3037Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3037TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3038 -/

def L3038Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3038Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3038Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3038Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3038Cert : NLICert6 := mkRad2Cert L3038Lo L3038Hi L3038Cq L3038Wq

def L3038W : Fin 6 → PInt := rad2W L3038Cert

theorem L3038W_le : ∀ i, (L3038Cert.wq i).toQ ≤ (L3038W i).toQ := rad2W_le _

theorem L3038W_nonneg : ∀ i, 0 ≤ (L3038Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3038Wq i).toQ := by fin_cases i <;> norm_num [L3038Wq, QR.toQ]
  exact h

theorem L3038Shape : L3038Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3038Hlo : ∀ i, ((L3038Lo i).toQ : ℝ) ≤ ((L3038Cq i).toQ : ℝ) := by
  intro i
  have h : (L3038Lo i).toQ ≤ (L3038Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3038Hhi : ∀ i, ((L3038Cq i).toQ : ℝ) ≤ ((L3038Hi i).toQ : ℝ) := by
  intro i
  have h : (L3038Cq i).toQ ≤ (L3038Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3038Hwlo : ∀ i, ((L3038Cq i).toQ : ℝ) - ((L3038Lo i).toQ : ℝ) ≤ ((L3038Wq i).toQ : ℝ) := by
  intro i
  have h : (L3038Cq i).toQ - (L3038Lo i).toQ ≤ (L3038Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3038Hwhi : ∀ i, ((L3038Hi i).toQ : ℝ) - ((L3038Cq i).toQ : ℝ) ≤ ((L3038Wq i).toQ : ℝ) := by
  intro i
  have h : (L3038Hi i).toQ - (L3038Cq i).toQ ≤ (L3038Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3038Ctx : NLCtx L3038Cert :=
  mkCtx L3038Cert L3038Hlo L3038Hhi L3038Hwlo L3038Hwhi

/-- **The packed terminal accepts `L3038`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3038Term : pCheckTerm L3038W L3038Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3038TermPos : ∀ x ∈ L3038Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3038Ctx) L3038W_le L3038W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3038Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3038Shape pshapes_len)
    L3038Shape hpos hfoldPS L3038Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3038Bank {x : Fin 6 → ℝ} (hx : x ∈ L3038Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3038TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3039 -/

def L3039Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3039Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3039Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3039Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3039Cert : NLICert6 := mkRad2Cert L3039Lo L3039Hi L3039Cq L3039Wq

def L3039W : Fin 6 → PInt := rad2W L3039Cert

theorem L3039W_le : ∀ i, (L3039Cert.wq i).toQ ≤ (L3039W i).toQ := rad2W_le _

theorem L3039W_nonneg : ∀ i, 0 ≤ (L3039Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3039Wq i).toQ := by fin_cases i <;> norm_num [L3039Wq, QR.toQ]
  exact h

theorem L3039Shape : L3039Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3039Hlo : ∀ i, ((L3039Lo i).toQ : ℝ) ≤ ((L3039Cq i).toQ : ℝ) := by
  intro i
  have h : (L3039Lo i).toQ ≤ (L3039Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3039Hhi : ∀ i, ((L3039Cq i).toQ : ℝ) ≤ ((L3039Hi i).toQ : ℝ) := by
  intro i
  have h : (L3039Cq i).toQ ≤ (L3039Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3039Hwlo : ∀ i, ((L3039Cq i).toQ : ℝ) - ((L3039Lo i).toQ : ℝ) ≤ ((L3039Wq i).toQ : ℝ) := by
  intro i
  have h : (L3039Cq i).toQ - (L3039Lo i).toQ ≤ (L3039Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3039Hwhi : ∀ i, ((L3039Hi i).toQ : ℝ) - ((L3039Cq i).toQ : ℝ) ≤ ((L3039Wq i).toQ : ℝ) := by
  intro i
  have h : (L3039Hi i).toQ - (L3039Cq i).toQ ≤ (L3039Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3039Ctx : NLCtx L3039Cert :=
  mkCtx L3039Cert L3039Hlo L3039Hhi L3039Hwlo L3039Hwhi

/-- **The packed terminal accepts `L3039`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3039Term : pCheckTerm L3039W L3039Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3039TermPos : ∀ x ∈ L3039Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3039Ctx) L3039W_le L3039W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3039Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3039Shape pshapes_len)
    L3039Shape hpos hfoldPS L3039Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3039Bank {x : Fin 6 → ℝ} (hx : x ∈ L3039Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3039TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
