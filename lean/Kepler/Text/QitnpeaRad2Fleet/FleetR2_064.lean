/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_064 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1024 -/

def L1024Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1024Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1024Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1024Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1024Cert : NLICert6 := mkRad2Cert L1024Lo L1024Hi L1024Cq L1024Wq

def L1024W : Fin 6 → PInt := rad2W L1024Cert

theorem L1024W_le : ∀ i, (L1024Cert.wq i).toQ ≤ (L1024W i).toQ := rad2W_le _

theorem L1024W_nonneg : ∀ i, 0 ≤ (L1024Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1024Wq i).toQ := by fin_cases i <;> norm_num [L1024Wq, QR.toQ]
  exact h

theorem L1024Shape : L1024Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1024Hlo : ∀ i, ((L1024Lo i).toQ : ℝ) ≤ ((L1024Cq i).toQ : ℝ) := by
  intro i
  have h : (L1024Lo i).toQ ≤ (L1024Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1024Hhi : ∀ i, ((L1024Cq i).toQ : ℝ) ≤ ((L1024Hi i).toQ : ℝ) := by
  intro i
  have h : (L1024Cq i).toQ ≤ (L1024Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1024Hwlo : ∀ i, ((L1024Cq i).toQ : ℝ) - ((L1024Lo i).toQ : ℝ) ≤ ((L1024Wq i).toQ : ℝ) := by
  intro i
  have h : (L1024Cq i).toQ - (L1024Lo i).toQ ≤ (L1024Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1024Hwhi : ∀ i, ((L1024Hi i).toQ : ℝ) - ((L1024Cq i).toQ : ℝ) ≤ ((L1024Wq i).toQ : ℝ) := by
  intro i
  have h : (L1024Hi i).toQ - (L1024Cq i).toQ ≤ (L1024Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1024Ctx : NLCtx L1024Cert :=
  mkCtx L1024Cert L1024Hlo L1024Hhi L1024Hwlo L1024Hwhi

/-- **The packed terminal accepts `L1024`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1024Term : pCheckTerm L1024W L1024Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1024TermPos : ∀ x ∈ L1024Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1024Ctx) L1024W_le L1024W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1024Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1024Shape pshapes_len)
    L1024Shape hpos hfoldPS L1024Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1024Bank {x : Fin 6 → ℝ} (hx : x ∈ L1024Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1024TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1025 -/

def L1025Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1025Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1025Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1025Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1025Cert : NLICert6 := mkRad2Cert L1025Lo L1025Hi L1025Cq L1025Wq

def L1025W : Fin 6 → PInt := rad2W L1025Cert

theorem L1025W_le : ∀ i, (L1025Cert.wq i).toQ ≤ (L1025W i).toQ := rad2W_le _

theorem L1025W_nonneg : ∀ i, 0 ≤ (L1025Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1025Wq i).toQ := by fin_cases i <;> norm_num [L1025Wq, QR.toQ]
  exact h

theorem L1025Shape : L1025Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1025Hlo : ∀ i, ((L1025Lo i).toQ : ℝ) ≤ ((L1025Cq i).toQ : ℝ) := by
  intro i
  have h : (L1025Lo i).toQ ≤ (L1025Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1025Hhi : ∀ i, ((L1025Cq i).toQ : ℝ) ≤ ((L1025Hi i).toQ : ℝ) := by
  intro i
  have h : (L1025Cq i).toQ ≤ (L1025Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1025Hwlo : ∀ i, ((L1025Cq i).toQ : ℝ) - ((L1025Lo i).toQ : ℝ) ≤ ((L1025Wq i).toQ : ℝ) := by
  intro i
  have h : (L1025Cq i).toQ - (L1025Lo i).toQ ≤ (L1025Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1025Hwhi : ∀ i, ((L1025Hi i).toQ : ℝ) - ((L1025Cq i).toQ : ℝ) ≤ ((L1025Wq i).toQ : ℝ) := by
  intro i
  have h : (L1025Hi i).toQ - (L1025Cq i).toQ ≤ (L1025Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1025Ctx : NLCtx L1025Cert :=
  mkCtx L1025Cert L1025Hlo L1025Hhi L1025Hwlo L1025Hwhi

/-- **The packed terminal accepts `L1025`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1025Term : pCheckTerm L1025W L1025Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1025TermPos : ∀ x ∈ L1025Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1025Ctx) L1025W_le L1025W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1025Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1025Shape pshapes_len)
    L1025Shape hpos hfoldPS L1025Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1025Bank {x : Fin 6 → ℝ} (hx : x ∈ L1025Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1025TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1026 -/

def L1026Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1026Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1026Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1026Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1026Cert : NLICert6 := mkRad2Cert L1026Lo L1026Hi L1026Cq L1026Wq

def L1026W : Fin 6 → PInt := rad2W L1026Cert

theorem L1026W_le : ∀ i, (L1026Cert.wq i).toQ ≤ (L1026W i).toQ := rad2W_le _

theorem L1026W_nonneg : ∀ i, 0 ≤ (L1026Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1026Wq i).toQ := by fin_cases i <;> norm_num [L1026Wq, QR.toQ]
  exact h

theorem L1026Shape : L1026Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1026Hlo : ∀ i, ((L1026Lo i).toQ : ℝ) ≤ ((L1026Cq i).toQ : ℝ) := by
  intro i
  have h : (L1026Lo i).toQ ≤ (L1026Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1026Hhi : ∀ i, ((L1026Cq i).toQ : ℝ) ≤ ((L1026Hi i).toQ : ℝ) := by
  intro i
  have h : (L1026Cq i).toQ ≤ (L1026Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1026Hwlo : ∀ i, ((L1026Cq i).toQ : ℝ) - ((L1026Lo i).toQ : ℝ) ≤ ((L1026Wq i).toQ : ℝ) := by
  intro i
  have h : (L1026Cq i).toQ - (L1026Lo i).toQ ≤ (L1026Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1026Hwhi : ∀ i, ((L1026Hi i).toQ : ℝ) - ((L1026Cq i).toQ : ℝ) ≤ ((L1026Wq i).toQ : ℝ) := by
  intro i
  have h : (L1026Hi i).toQ - (L1026Cq i).toQ ≤ (L1026Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1026Ctx : NLCtx L1026Cert :=
  mkCtx L1026Cert L1026Hlo L1026Hhi L1026Hwlo L1026Hwhi

/-- **The packed terminal accepts `L1026`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1026Term : pCheckTerm L1026W L1026Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1026TermPos : ∀ x ∈ L1026Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1026Ctx) L1026W_le L1026W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1026Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1026Shape pshapes_len)
    L1026Shape hpos hfoldPS L1026Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1026Bank {x : Fin 6 → ℝ} (hx : x ∈ L1026Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1026TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1027 -/

def L1027Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1027Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1027Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1027Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1027Cert : NLICert6 := mkRad2Cert L1027Lo L1027Hi L1027Cq L1027Wq

def L1027W : Fin 6 → PInt := rad2W L1027Cert

theorem L1027W_le : ∀ i, (L1027Cert.wq i).toQ ≤ (L1027W i).toQ := rad2W_le _

theorem L1027W_nonneg : ∀ i, 0 ≤ (L1027Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1027Wq i).toQ := by fin_cases i <;> norm_num [L1027Wq, QR.toQ]
  exact h

theorem L1027Shape : L1027Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1027Hlo : ∀ i, ((L1027Lo i).toQ : ℝ) ≤ ((L1027Cq i).toQ : ℝ) := by
  intro i
  have h : (L1027Lo i).toQ ≤ (L1027Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1027Hhi : ∀ i, ((L1027Cq i).toQ : ℝ) ≤ ((L1027Hi i).toQ : ℝ) := by
  intro i
  have h : (L1027Cq i).toQ ≤ (L1027Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1027Hwlo : ∀ i, ((L1027Cq i).toQ : ℝ) - ((L1027Lo i).toQ : ℝ) ≤ ((L1027Wq i).toQ : ℝ) := by
  intro i
  have h : (L1027Cq i).toQ - (L1027Lo i).toQ ≤ (L1027Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1027Hwhi : ∀ i, ((L1027Hi i).toQ : ℝ) - ((L1027Cq i).toQ : ℝ) ≤ ((L1027Wq i).toQ : ℝ) := by
  intro i
  have h : (L1027Hi i).toQ - (L1027Cq i).toQ ≤ (L1027Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1027Ctx : NLCtx L1027Cert :=
  mkCtx L1027Cert L1027Hlo L1027Hhi L1027Hwlo L1027Hwhi

/-- **The packed terminal accepts `L1027`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1027Term : pCheckTerm L1027W L1027Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1027TermPos : ∀ x ∈ L1027Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1027Ctx) L1027W_le L1027W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1027Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1027Shape pshapes_len)
    L1027Shape hpos hfoldPS L1027Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1027Bank {x : Fin 6 → ℝ} (hx : x ∈ L1027Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1027TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1028 -/

def L1028Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1028Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1028Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1028Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1028Cert : NLICert6 := mkRad2Cert L1028Lo L1028Hi L1028Cq L1028Wq

def L1028W : Fin 6 → PInt := rad2W L1028Cert

theorem L1028W_le : ∀ i, (L1028Cert.wq i).toQ ≤ (L1028W i).toQ := rad2W_le _

theorem L1028W_nonneg : ∀ i, 0 ≤ (L1028Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1028Wq i).toQ := by fin_cases i <;> norm_num [L1028Wq, QR.toQ]
  exact h

theorem L1028Shape : L1028Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1028Hlo : ∀ i, ((L1028Lo i).toQ : ℝ) ≤ ((L1028Cq i).toQ : ℝ) := by
  intro i
  have h : (L1028Lo i).toQ ≤ (L1028Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1028Hhi : ∀ i, ((L1028Cq i).toQ : ℝ) ≤ ((L1028Hi i).toQ : ℝ) := by
  intro i
  have h : (L1028Cq i).toQ ≤ (L1028Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1028Hwlo : ∀ i, ((L1028Cq i).toQ : ℝ) - ((L1028Lo i).toQ : ℝ) ≤ ((L1028Wq i).toQ : ℝ) := by
  intro i
  have h : (L1028Cq i).toQ - (L1028Lo i).toQ ≤ (L1028Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1028Hwhi : ∀ i, ((L1028Hi i).toQ : ℝ) - ((L1028Cq i).toQ : ℝ) ≤ ((L1028Wq i).toQ : ℝ) := by
  intro i
  have h : (L1028Hi i).toQ - (L1028Cq i).toQ ≤ (L1028Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1028Ctx : NLCtx L1028Cert :=
  mkCtx L1028Cert L1028Hlo L1028Hhi L1028Hwlo L1028Hwhi

/-- **The packed terminal accepts `L1028`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1028Term : pCheckTerm L1028W L1028Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1028TermPos : ∀ x ∈ L1028Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1028Ctx) L1028W_le L1028W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1028Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1028Shape pshapes_len)
    L1028Shape hpos hfoldPS L1028Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1028Bank {x : Fin 6 → ℝ} (hx : x ∈ L1028Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1028TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1029 -/

def L1029Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1029Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1029Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1029Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1029Cert : NLICert6 := mkRad2Cert L1029Lo L1029Hi L1029Cq L1029Wq

def L1029W : Fin 6 → PInt := rad2W L1029Cert

theorem L1029W_le : ∀ i, (L1029Cert.wq i).toQ ≤ (L1029W i).toQ := rad2W_le _

theorem L1029W_nonneg : ∀ i, 0 ≤ (L1029Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1029Wq i).toQ := by fin_cases i <;> norm_num [L1029Wq, QR.toQ]
  exact h

theorem L1029Shape : L1029Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1029Hlo : ∀ i, ((L1029Lo i).toQ : ℝ) ≤ ((L1029Cq i).toQ : ℝ) := by
  intro i
  have h : (L1029Lo i).toQ ≤ (L1029Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1029Hhi : ∀ i, ((L1029Cq i).toQ : ℝ) ≤ ((L1029Hi i).toQ : ℝ) := by
  intro i
  have h : (L1029Cq i).toQ ≤ (L1029Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1029Hwlo : ∀ i, ((L1029Cq i).toQ : ℝ) - ((L1029Lo i).toQ : ℝ) ≤ ((L1029Wq i).toQ : ℝ) := by
  intro i
  have h : (L1029Cq i).toQ - (L1029Lo i).toQ ≤ (L1029Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1029Hwhi : ∀ i, ((L1029Hi i).toQ : ℝ) - ((L1029Cq i).toQ : ℝ) ≤ ((L1029Wq i).toQ : ℝ) := by
  intro i
  have h : (L1029Hi i).toQ - (L1029Cq i).toQ ≤ (L1029Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1029Ctx : NLCtx L1029Cert :=
  mkCtx L1029Cert L1029Hlo L1029Hhi L1029Hwlo L1029Hwhi

/-- **The packed terminal accepts `L1029`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1029Term : pCheckTerm L1029W L1029Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1029TermPos : ∀ x ∈ L1029Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1029Ctx) L1029W_le L1029W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1029Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1029Shape pshapes_len)
    L1029Shape hpos hfoldPS L1029Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1029Bank {x : Fin 6 → ℝ} (hx : x ∈ L1029Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1029TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1030 -/

def L1030Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1030Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1030Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1030Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1030Cert : NLICert6 := mkRad2Cert L1030Lo L1030Hi L1030Cq L1030Wq

def L1030W : Fin 6 → PInt := rad2W L1030Cert

theorem L1030W_le : ∀ i, (L1030Cert.wq i).toQ ≤ (L1030W i).toQ := rad2W_le _

theorem L1030W_nonneg : ∀ i, 0 ≤ (L1030Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1030Wq i).toQ := by fin_cases i <;> norm_num [L1030Wq, QR.toQ]
  exact h

theorem L1030Shape : L1030Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1030Hlo : ∀ i, ((L1030Lo i).toQ : ℝ) ≤ ((L1030Cq i).toQ : ℝ) := by
  intro i
  have h : (L1030Lo i).toQ ≤ (L1030Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1030Hhi : ∀ i, ((L1030Cq i).toQ : ℝ) ≤ ((L1030Hi i).toQ : ℝ) := by
  intro i
  have h : (L1030Cq i).toQ ≤ (L1030Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1030Hwlo : ∀ i, ((L1030Cq i).toQ : ℝ) - ((L1030Lo i).toQ : ℝ) ≤ ((L1030Wq i).toQ : ℝ) := by
  intro i
  have h : (L1030Cq i).toQ - (L1030Lo i).toQ ≤ (L1030Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1030Hwhi : ∀ i, ((L1030Hi i).toQ : ℝ) - ((L1030Cq i).toQ : ℝ) ≤ ((L1030Wq i).toQ : ℝ) := by
  intro i
  have h : (L1030Hi i).toQ - (L1030Cq i).toQ ≤ (L1030Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1030Ctx : NLCtx L1030Cert :=
  mkCtx L1030Cert L1030Hlo L1030Hhi L1030Hwlo L1030Hwhi

/-- **The packed terminal accepts `L1030`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1030Term : pCheckTerm L1030W L1030Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1030TermPos : ∀ x ∈ L1030Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1030Ctx) L1030W_le L1030W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1030Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1030Shape pshapes_len)
    L1030Shape hpos hfoldPS L1030Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1030Bank {x : Fin 6 → ℝ} (hx : x ∈ L1030Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1030TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1031 -/

def L1031Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1031Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1031Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1031Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1031Cert : NLICert6 := mkRad2Cert L1031Lo L1031Hi L1031Cq L1031Wq

def L1031W : Fin 6 → PInt := rad2W L1031Cert

theorem L1031W_le : ∀ i, (L1031Cert.wq i).toQ ≤ (L1031W i).toQ := rad2W_le _

theorem L1031W_nonneg : ∀ i, 0 ≤ (L1031Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1031Wq i).toQ := by fin_cases i <;> norm_num [L1031Wq, QR.toQ]
  exact h

theorem L1031Shape : L1031Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1031Hlo : ∀ i, ((L1031Lo i).toQ : ℝ) ≤ ((L1031Cq i).toQ : ℝ) := by
  intro i
  have h : (L1031Lo i).toQ ≤ (L1031Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1031Hhi : ∀ i, ((L1031Cq i).toQ : ℝ) ≤ ((L1031Hi i).toQ : ℝ) := by
  intro i
  have h : (L1031Cq i).toQ ≤ (L1031Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1031Hwlo : ∀ i, ((L1031Cq i).toQ : ℝ) - ((L1031Lo i).toQ : ℝ) ≤ ((L1031Wq i).toQ : ℝ) := by
  intro i
  have h : (L1031Cq i).toQ - (L1031Lo i).toQ ≤ (L1031Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1031Hwhi : ∀ i, ((L1031Hi i).toQ : ℝ) - ((L1031Cq i).toQ : ℝ) ≤ ((L1031Wq i).toQ : ℝ) := by
  intro i
  have h : (L1031Hi i).toQ - (L1031Cq i).toQ ≤ (L1031Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1031Ctx : NLCtx L1031Cert :=
  mkCtx L1031Cert L1031Hlo L1031Hhi L1031Hwlo L1031Hwhi

/-- **The packed terminal accepts `L1031`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1031Term : pCheckTerm L1031W L1031Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1031TermPos : ∀ x ∈ L1031Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1031Ctx) L1031W_le L1031W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1031Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1031Shape pshapes_len)
    L1031Shape hpos hfoldPS L1031Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1031Bank {x : Fin 6 → ℝ} (hx : x ∈ L1031Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1031TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1032 -/

def L1032Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1032Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1032Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1032Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1032Cert : NLICert6 := mkRad2Cert L1032Lo L1032Hi L1032Cq L1032Wq

def L1032W : Fin 6 → PInt := rad2W L1032Cert

theorem L1032W_le : ∀ i, (L1032Cert.wq i).toQ ≤ (L1032W i).toQ := rad2W_le _

theorem L1032W_nonneg : ∀ i, 0 ≤ (L1032Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1032Wq i).toQ := by fin_cases i <;> norm_num [L1032Wq, QR.toQ]
  exact h

theorem L1032Shape : L1032Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1032Hlo : ∀ i, ((L1032Lo i).toQ : ℝ) ≤ ((L1032Cq i).toQ : ℝ) := by
  intro i
  have h : (L1032Lo i).toQ ≤ (L1032Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1032Hhi : ∀ i, ((L1032Cq i).toQ : ℝ) ≤ ((L1032Hi i).toQ : ℝ) := by
  intro i
  have h : (L1032Cq i).toQ ≤ (L1032Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1032Hwlo : ∀ i, ((L1032Cq i).toQ : ℝ) - ((L1032Lo i).toQ : ℝ) ≤ ((L1032Wq i).toQ : ℝ) := by
  intro i
  have h : (L1032Cq i).toQ - (L1032Lo i).toQ ≤ (L1032Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1032Hwhi : ∀ i, ((L1032Hi i).toQ : ℝ) - ((L1032Cq i).toQ : ℝ) ≤ ((L1032Wq i).toQ : ℝ) := by
  intro i
  have h : (L1032Hi i).toQ - (L1032Cq i).toQ ≤ (L1032Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1032Ctx : NLCtx L1032Cert :=
  mkCtx L1032Cert L1032Hlo L1032Hhi L1032Hwlo L1032Hwhi

/-- **The packed terminal accepts `L1032`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1032Term : pCheckTerm L1032W L1032Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1032TermPos : ∀ x ∈ L1032Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1032Ctx) L1032W_le L1032W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1032Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1032Shape pshapes_len)
    L1032Shape hpos hfoldPS L1032Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1032Bank {x : Fin 6 → ℝ} (hx : x ∈ L1032Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1032TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1033 -/

def L1033Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1033Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1033Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1033Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1033Cert : NLICert6 := mkRad2Cert L1033Lo L1033Hi L1033Cq L1033Wq

def L1033W : Fin 6 → PInt := rad2W L1033Cert

theorem L1033W_le : ∀ i, (L1033Cert.wq i).toQ ≤ (L1033W i).toQ := rad2W_le _

theorem L1033W_nonneg : ∀ i, 0 ≤ (L1033Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1033Wq i).toQ := by fin_cases i <;> norm_num [L1033Wq, QR.toQ]
  exact h

theorem L1033Shape : L1033Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1033Hlo : ∀ i, ((L1033Lo i).toQ : ℝ) ≤ ((L1033Cq i).toQ : ℝ) := by
  intro i
  have h : (L1033Lo i).toQ ≤ (L1033Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1033Hhi : ∀ i, ((L1033Cq i).toQ : ℝ) ≤ ((L1033Hi i).toQ : ℝ) := by
  intro i
  have h : (L1033Cq i).toQ ≤ (L1033Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1033Hwlo : ∀ i, ((L1033Cq i).toQ : ℝ) - ((L1033Lo i).toQ : ℝ) ≤ ((L1033Wq i).toQ : ℝ) := by
  intro i
  have h : (L1033Cq i).toQ - (L1033Lo i).toQ ≤ (L1033Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1033Hwhi : ∀ i, ((L1033Hi i).toQ : ℝ) - ((L1033Cq i).toQ : ℝ) ≤ ((L1033Wq i).toQ : ℝ) := by
  intro i
  have h : (L1033Hi i).toQ - (L1033Cq i).toQ ≤ (L1033Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1033Ctx : NLCtx L1033Cert :=
  mkCtx L1033Cert L1033Hlo L1033Hhi L1033Hwlo L1033Hwhi

/-- **The packed terminal accepts `L1033`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1033Term : pCheckTerm L1033W L1033Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1033TermPos : ∀ x ∈ L1033Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1033Ctx) L1033W_le L1033W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1033Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1033Shape pshapes_len)
    L1033Shape hpos hfoldPS L1033Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1033Bank {x : Fin 6 → ℝ} (hx : x ∈ L1033Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1033TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1034 -/

def L1034Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1034Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1034Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1034Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1034Cert : NLICert6 := mkRad2Cert L1034Lo L1034Hi L1034Cq L1034Wq

def L1034W : Fin 6 → PInt := rad2W L1034Cert

theorem L1034W_le : ∀ i, (L1034Cert.wq i).toQ ≤ (L1034W i).toQ := rad2W_le _

theorem L1034W_nonneg : ∀ i, 0 ≤ (L1034Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1034Wq i).toQ := by fin_cases i <;> norm_num [L1034Wq, QR.toQ]
  exact h

theorem L1034Shape : L1034Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1034Hlo : ∀ i, ((L1034Lo i).toQ : ℝ) ≤ ((L1034Cq i).toQ : ℝ) := by
  intro i
  have h : (L1034Lo i).toQ ≤ (L1034Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1034Hhi : ∀ i, ((L1034Cq i).toQ : ℝ) ≤ ((L1034Hi i).toQ : ℝ) := by
  intro i
  have h : (L1034Cq i).toQ ≤ (L1034Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1034Hwlo : ∀ i, ((L1034Cq i).toQ : ℝ) - ((L1034Lo i).toQ : ℝ) ≤ ((L1034Wq i).toQ : ℝ) := by
  intro i
  have h : (L1034Cq i).toQ - (L1034Lo i).toQ ≤ (L1034Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1034Hwhi : ∀ i, ((L1034Hi i).toQ : ℝ) - ((L1034Cq i).toQ : ℝ) ≤ ((L1034Wq i).toQ : ℝ) := by
  intro i
  have h : (L1034Hi i).toQ - (L1034Cq i).toQ ≤ (L1034Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1034Ctx : NLCtx L1034Cert :=
  mkCtx L1034Cert L1034Hlo L1034Hhi L1034Hwlo L1034Hwhi

/-- **The packed terminal accepts `L1034`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1034Term : pCheckTerm L1034W L1034Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1034TermPos : ∀ x ∈ L1034Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1034Ctx) L1034W_le L1034W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1034Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1034Shape pshapes_len)
    L1034Shape hpos hfoldPS L1034Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1034Bank {x : Fin 6 → ℝ} (hx : x ∈ L1034Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1034TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1035 -/

def L1035Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1035Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1035Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1035Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1035Cert : NLICert6 := mkRad2Cert L1035Lo L1035Hi L1035Cq L1035Wq

def L1035W : Fin 6 → PInt := rad2W L1035Cert

theorem L1035W_le : ∀ i, (L1035Cert.wq i).toQ ≤ (L1035W i).toQ := rad2W_le _

theorem L1035W_nonneg : ∀ i, 0 ≤ (L1035Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1035Wq i).toQ := by fin_cases i <;> norm_num [L1035Wq, QR.toQ]
  exact h

theorem L1035Shape : L1035Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1035Hlo : ∀ i, ((L1035Lo i).toQ : ℝ) ≤ ((L1035Cq i).toQ : ℝ) := by
  intro i
  have h : (L1035Lo i).toQ ≤ (L1035Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1035Hhi : ∀ i, ((L1035Cq i).toQ : ℝ) ≤ ((L1035Hi i).toQ : ℝ) := by
  intro i
  have h : (L1035Cq i).toQ ≤ (L1035Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1035Hwlo : ∀ i, ((L1035Cq i).toQ : ℝ) - ((L1035Lo i).toQ : ℝ) ≤ ((L1035Wq i).toQ : ℝ) := by
  intro i
  have h : (L1035Cq i).toQ - (L1035Lo i).toQ ≤ (L1035Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1035Hwhi : ∀ i, ((L1035Hi i).toQ : ℝ) - ((L1035Cq i).toQ : ℝ) ≤ ((L1035Wq i).toQ : ℝ) := by
  intro i
  have h : (L1035Hi i).toQ - (L1035Cq i).toQ ≤ (L1035Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1035Ctx : NLCtx L1035Cert :=
  mkCtx L1035Cert L1035Hlo L1035Hhi L1035Hwlo L1035Hwhi

/-- **The packed terminal accepts `L1035`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1035Term : pCheckTerm L1035W L1035Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1035TermPos : ∀ x ∈ L1035Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1035Ctx) L1035W_le L1035W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1035Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1035Shape pshapes_len)
    L1035Shape hpos hfoldPS L1035Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1035Bank {x : Fin 6 → ℝ} (hx : x ∈ L1035Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1035TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1036 -/

def L1036Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1036Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1036Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1036Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1036Cert : NLICert6 := mkRad2Cert L1036Lo L1036Hi L1036Cq L1036Wq

def L1036W : Fin 6 → PInt := rad2W L1036Cert

theorem L1036W_le : ∀ i, (L1036Cert.wq i).toQ ≤ (L1036W i).toQ := rad2W_le _

theorem L1036W_nonneg : ∀ i, 0 ≤ (L1036Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1036Wq i).toQ := by fin_cases i <;> norm_num [L1036Wq, QR.toQ]
  exact h

theorem L1036Shape : L1036Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1036Hlo : ∀ i, ((L1036Lo i).toQ : ℝ) ≤ ((L1036Cq i).toQ : ℝ) := by
  intro i
  have h : (L1036Lo i).toQ ≤ (L1036Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1036Hhi : ∀ i, ((L1036Cq i).toQ : ℝ) ≤ ((L1036Hi i).toQ : ℝ) := by
  intro i
  have h : (L1036Cq i).toQ ≤ (L1036Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1036Hwlo : ∀ i, ((L1036Cq i).toQ : ℝ) - ((L1036Lo i).toQ : ℝ) ≤ ((L1036Wq i).toQ : ℝ) := by
  intro i
  have h : (L1036Cq i).toQ - (L1036Lo i).toQ ≤ (L1036Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1036Hwhi : ∀ i, ((L1036Hi i).toQ : ℝ) - ((L1036Cq i).toQ : ℝ) ≤ ((L1036Wq i).toQ : ℝ) := by
  intro i
  have h : (L1036Hi i).toQ - (L1036Cq i).toQ ≤ (L1036Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1036Ctx : NLCtx L1036Cert :=
  mkCtx L1036Cert L1036Hlo L1036Hhi L1036Hwlo L1036Hwhi

/-- **The packed terminal accepts `L1036`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1036Term : pCheckTerm L1036W L1036Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1036TermPos : ∀ x ∈ L1036Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1036Ctx) L1036W_le L1036W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1036Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1036Shape pshapes_len)
    L1036Shape hpos hfoldPS L1036Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1036Bank {x : Fin 6 → ℝ} (hx : x ∈ L1036Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1036TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1037 -/

def L1037Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1037Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1037Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1037Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1037Cert : NLICert6 := mkRad2Cert L1037Lo L1037Hi L1037Cq L1037Wq

def L1037W : Fin 6 → PInt := rad2W L1037Cert

theorem L1037W_le : ∀ i, (L1037Cert.wq i).toQ ≤ (L1037W i).toQ := rad2W_le _

theorem L1037W_nonneg : ∀ i, 0 ≤ (L1037Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1037Wq i).toQ := by fin_cases i <;> norm_num [L1037Wq, QR.toQ]
  exact h

theorem L1037Shape : L1037Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1037Hlo : ∀ i, ((L1037Lo i).toQ : ℝ) ≤ ((L1037Cq i).toQ : ℝ) := by
  intro i
  have h : (L1037Lo i).toQ ≤ (L1037Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1037Hhi : ∀ i, ((L1037Cq i).toQ : ℝ) ≤ ((L1037Hi i).toQ : ℝ) := by
  intro i
  have h : (L1037Cq i).toQ ≤ (L1037Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1037Hwlo : ∀ i, ((L1037Cq i).toQ : ℝ) - ((L1037Lo i).toQ : ℝ) ≤ ((L1037Wq i).toQ : ℝ) := by
  intro i
  have h : (L1037Cq i).toQ - (L1037Lo i).toQ ≤ (L1037Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1037Hwhi : ∀ i, ((L1037Hi i).toQ : ℝ) - ((L1037Cq i).toQ : ℝ) ≤ ((L1037Wq i).toQ : ℝ) := by
  intro i
  have h : (L1037Hi i).toQ - (L1037Cq i).toQ ≤ (L1037Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1037Ctx : NLCtx L1037Cert :=
  mkCtx L1037Cert L1037Hlo L1037Hhi L1037Hwlo L1037Hwhi

/-- **The packed terminal accepts `L1037`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1037Term : pCheckTerm L1037W L1037Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1037TermPos : ∀ x ∈ L1037Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1037Ctx) L1037W_le L1037W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1037Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1037Shape pshapes_len)
    L1037Shape hpos hfoldPS L1037Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1037Bank {x : Fin 6 → ℝ} (hx : x ∈ L1037Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1037TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1038 -/

def L1038Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1038Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1038Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1038Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1038Cert : NLICert6 := mkRad2Cert L1038Lo L1038Hi L1038Cq L1038Wq

def L1038W : Fin 6 → PInt := rad2W L1038Cert

theorem L1038W_le : ∀ i, (L1038Cert.wq i).toQ ≤ (L1038W i).toQ := rad2W_le _

theorem L1038W_nonneg : ∀ i, 0 ≤ (L1038Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1038Wq i).toQ := by fin_cases i <;> norm_num [L1038Wq, QR.toQ]
  exact h

theorem L1038Shape : L1038Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1038Hlo : ∀ i, ((L1038Lo i).toQ : ℝ) ≤ ((L1038Cq i).toQ : ℝ) := by
  intro i
  have h : (L1038Lo i).toQ ≤ (L1038Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1038Hhi : ∀ i, ((L1038Cq i).toQ : ℝ) ≤ ((L1038Hi i).toQ : ℝ) := by
  intro i
  have h : (L1038Cq i).toQ ≤ (L1038Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1038Hwlo : ∀ i, ((L1038Cq i).toQ : ℝ) - ((L1038Lo i).toQ : ℝ) ≤ ((L1038Wq i).toQ : ℝ) := by
  intro i
  have h : (L1038Cq i).toQ - (L1038Lo i).toQ ≤ (L1038Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1038Hwhi : ∀ i, ((L1038Hi i).toQ : ℝ) - ((L1038Cq i).toQ : ℝ) ≤ ((L1038Wq i).toQ : ℝ) := by
  intro i
  have h : (L1038Hi i).toQ - (L1038Cq i).toQ ≤ (L1038Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1038Ctx : NLCtx L1038Cert :=
  mkCtx L1038Cert L1038Hlo L1038Hhi L1038Hwlo L1038Hwhi

/-- **The packed terminal accepts `L1038`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1038Term : pCheckTerm L1038W L1038Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1038TermPos : ∀ x ∈ L1038Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1038Ctx) L1038W_le L1038W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1038Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1038Shape pshapes_len)
    L1038Shape hpos hfoldPS L1038Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1038Bank {x : Fin 6 → ℝ} (hx : x ∈ L1038Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1038TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1039 -/

def L1039Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1039Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1039Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1039Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1039Cert : NLICert6 := mkRad2Cert L1039Lo L1039Hi L1039Cq L1039Wq

def L1039W : Fin 6 → PInt := rad2W L1039Cert

theorem L1039W_le : ∀ i, (L1039Cert.wq i).toQ ≤ (L1039W i).toQ := rad2W_le _

theorem L1039W_nonneg : ∀ i, 0 ≤ (L1039Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1039Wq i).toQ := by fin_cases i <;> norm_num [L1039Wq, QR.toQ]
  exact h

theorem L1039Shape : L1039Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1039Hlo : ∀ i, ((L1039Lo i).toQ : ℝ) ≤ ((L1039Cq i).toQ : ℝ) := by
  intro i
  have h : (L1039Lo i).toQ ≤ (L1039Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1039Hhi : ∀ i, ((L1039Cq i).toQ : ℝ) ≤ ((L1039Hi i).toQ : ℝ) := by
  intro i
  have h : (L1039Cq i).toQ ≤ (L1039Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1039Hwlo : ∀ i, ((L1039Cq i).toQ : ℝ) - ((L1039Lo i).toQ : ℝ) ≤ ((L1039Wq i).toQ : ℝ) := by
  intro i
  have h : (L1039Cq i).toQ - (L1039Lo i).toQ ≤ (L1039Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1039Hwhi : ∀ i, ((L1039Hi i).toQ : ℝ) - ((L1039Cq i).toQ : ℝ) ≤ ((L1039Wq i).toQ : ℝ) := by
  intro i
  have h : (L1039Hi i).toQ - (L1039Cq i).toQ ≤ (L1039Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1039Ctx : NLCtx L1039Cert :=
  mkCtx L1039Cert L1039Hlo L1039Hhi L1039Hwlo L1039Hwhi

/-- **The packed terminal accepts `L1039`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1039Term : pCheckTerm L1039W L1039Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1039TermPos : ∀ x ∈ L1039Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1039Ctx) L1039W_le L1039W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1039Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1039Shape pshapes_len)
    L1039Shape hpos hfoldPS L1039Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1039Bank {x : Fin 6 → ℝ} (hx : x ∈ L1039Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1039TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
