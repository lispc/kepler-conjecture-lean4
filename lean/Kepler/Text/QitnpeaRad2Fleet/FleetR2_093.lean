/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_093 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1488 -/

def L1488Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1488Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1488Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1488Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1488Cert : NLICert6 := mkRad2Cert L1488Lo L1488Hi L1488Cq L1488Wq

def L1488W : Fin 6 → PInt := rad2W L1488Cert

theorem L1488W_le : ∀ i, (L1488Cert.wq i).toQ ≤ (L1488W i).toQ := rad2W_le _

theorem L1488W_nonneg : ∀ i, 0 ≤ (L1488Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1488Wq i).toQ := by fin_cases i <;> norm_num [L1488Wq, QR.toQ]
  exact h

theorem L1488Shape : L1488Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1488Hlo : ∀ i, ((L1488Lo i).toQ : ℝ) ≤ ((L1488Cq i).toQ : ℝ) := by
  intro i
  have h : (L1488Lo i).toQ ≤ (L1488Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1488Hhi : ∀ i, ((L1488Cq i).toQ : ℝ) ≤ ((L1488Hi i).toQ : ℝ) := by
  intro i
  have h : (L1488Cq i).toQ ≤ (L1488Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1488Hwlo : ∀ i, ((L1488Cq i).toQ : ℝ) - ((L1488Lo i).toQ : ℝ) ≤ ((L1488Wq i).toQ : ℝ) := by
  intro i
  have h : (L1488Cq i).toQ - (L1488Lo i).toQ ≤ (L1488Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1488Hwhi : ∀ i, ((L1488Hi i).toQ : ℝ) - ((L1488Cq i).toQ : ℝ) ≤ ((L1488Wq i).toQ : ℝ) := by
  intro i
  have h : (L1488Hi i).toQ - (L1488Cq i).toQ ≤ (L1488Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1488Ctx : NLCtx L1488Cert :=
  mkCtx L1488Cert L1488Hlo L1488Hhi L1488Hwlo L1488Hwhi

/-- **The packed terminal accepts `L1488`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1488Term : pCheckTerm L1488W L1488Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1488TermPos : ∀ x ∈ L1488Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1488Ctx) L1488W_le L1488W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1488Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1488Shape pshapes_len)
    L1488Shape hpos hfoldPS L1488Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1488Bank {x : Fin 6 → ℝ} (hx : x ∈ L1488Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1488TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1489 -/

def L1489Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1489Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1489Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1489Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1489Cert : NLICert6 := mkRad2Cert L1489Lo L1489Hi L1489Cq L1489Wq

def L1489W : Fin 6 → PInt := rad2W L1489Cert

theorem L1489W_le : ∀ i, (L1489Cert.wq i).toQ ≤ (L1489W i).toQ := rad2W_le _

theorem L1489W_nonneg : ∀ i, 0 ≤ (L1489Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1489Wq i).toQ := by fin_cases i <;> norm_num [L1489Wq, QR.toQ]
  exact h

theorem L1489Shape : L1489Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1489Hlo : ∀ i, ((L1489Lo i).toQ : ℝ) ≤ ((L1489Cq i).toQ : ℝ) := by
  intro i
  have h : (L1489Lo i).toQ ≤ (L1489Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1489Hhi : ∀ i, ((L1489Cq i).toQ : ℝ) ≤ ((L1489Hi i).toQ : ℝ) := by
  intro i
  have h : (L1489Cq i).toQ ≤ (L1489Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1489Hwlo : ∀ i, ((L1489Cq i).toQ : ℝ) - ((L1489Lo i).toQ : ℝ) ≤ ((L1489Wq i).toQ : ℝ) := by
  intro i
  have h : (L1489Cq i).toQ - (L1489Lo i).toQ ≤ (L1489Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1489Hwhi : ∀ i, ((L1489Hi i).toQ : ℝ) - ((L1489Cq i).toQ : ℝ) ≤ ((L1489Wq i).toQ : ℝ) := by
  intro i
  have h : (L1489Hi i).toQ - (L1489Cq i).toQ ≤ (L1489Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1489Ctx : NLCtx L1489Cert :=
  mkCtx L1489Cert L1489Hlo L1489Hhi L1489Hwlo L1489Hwhi

/-- **The packed terminal accepts `L1489`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1489Term : pCheckTerm L1489W L1489Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1489TermPos : ∀ x ∈ L1489Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1489Ctx) L1489W_le L1489W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1489Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1489Shape pshapes_len)
    L1489Shape hpos hfoldPS L1489Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1489Bank {x : Fin 6 → ℝ} (hx : x ∈ L1489Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1489TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1490 -/

def L1490Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1490Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1490Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1490Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1490Cert : NLICert6 := mkRad2Cert L1490Lo L1490Hi L1490Cq L1490Wq

def L1490W : Fin 6 → PInt := rad2W L1490Cert

theorem L1490W_le : ∀ i, (L1490Cert.wq i).toQ ≤ (L1490W i).toQ := rad2W_le _

theorem L1490W_nonneg : ∀ i, 0 ≤ (L1490Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1490Wq i).toQ := by fin_cases i <;> norm_num [L1490Wq, QR.toQ]
  exact h

theorem L1490Shape : L1490Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1490Hlo : ∀ i, ((L1490Lo i).toQ : ℝ) ≤ ((L1490Cq i).toQ : ℝ) := by
  intro i
  have h : (L1490Lo i).toQ ≤ (L1490Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1490Hhi : ∀ i, ((L1490Cq i).toQ : ℝ) ≤ ((L1490Hi i).toQ : ℝ) := by
  intro i
  have h : (L1490Cq i).toQ ≤ (L1490Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1490Hwlo : ∀ i, ((L1490Cq i).toQ : ℝ) - ((L1490Lo i).toQ : ℝ) ≤ ((L1490Wq i).toQ : ℝ) := by
  intro i
  have h : (L1490Cq i).toQ - (L1490Lo i).toQ ≤ (L1490Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1490Hwhi : ∀ i, ((L1490Hi i).toQ : ℝ) - ((L1490Cq i).toQ : ℝ) ≤ ((L1490Wq i).toQ : ℝ) := by
  intro i
  have h : (L1490Hi i).toQ - (L1490Cq i).toQ ≤ (L1490Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1490Ctx : NLCtx L1490Cert :=
  mkCtx L1490Cert L1490Hlo L1490Hhi L1490Hwlo L1490Hwhi

/-- **The packed terminal accepts `L1490`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1490Term : pCheckTerm L1490W L1490Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1490TermPos : ∀ x ∈ L1490Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1490Ctx) L1490W_le L1490W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1490Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1490Shape pshapes_len)
    L1490Shape hpos hfoldPS L1490Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1490Bank {x : Fin 6 → ℝ} (hx : x ∈ L1490Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1490TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1491 -/

def L1491Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1491Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1491Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1491Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1491Cert : NLICert6 := mkRad2Cert L1491Lo L1491Hi L1491Cq L1491Wq

def L1491W : Fin 6 → PInt := rad2W L1491Cert

theorem L1491W_le : ∀ i, (L1491Cert.wq i).toQ ≤ (L1491W i).toQ := rad2W_le _

theorem L1491W_nonneg : ∀ i, 0 ≤ (L1491Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1491Wq i).toQ := by fin_cases i <;> norm_num [L1491Wq, QR.toQ]
  exact h

theorem L1491Shape : L1491Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1491Hlo : ∀ i, ((L1491Lo i).toQ : ℝ) ≤ ((L1491Cq i).toQ : ℝ) := by
  intro i
  have h : (L1491Lo i).toQ ≤ (L1491Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1491Hhi : ∀ i, ((L1491Cq i).toQ : ℝ) ≤ ((L1491Hi i).toQ : ℝ) := by
  intro i
  have h : (L1491Cq i).toQ ≤ (L1491Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1491Hwlo : ∀ i, ((L1491Cq i).toQ : ℝ) - ((L1491Lo i).toQ : ℝ) ≤ ((L1491Wq i).toQ : ℝ) := by
  intro i
  have h : (L1491Cq i).toQ - (L1491Lo i).toQ ≤ (L1491Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1491Hwhi : ∀ i, ((L1491Hi i).toQ : ℝ) - ((L1491Cq i).toQ : ℝ) ≤ ((L1491Wq i).toQ : ℝ) := by
  intro i
  have h : (L1491Hi i).toQ - (L1491Cq i).toQ ≤ (L1491Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1491Ctx : NLCtx L1491Cert :=
  mkCtx L1491Cert L1491Hlo L1491Hhi L1491Hwlo L1491Hwhi

/-- **The packed terminal accepts `L1491`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1491Term : pCheckTerm L1491W L1491Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1491TermPos : ∀ x ∈ L1491Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1491Ctx) L1491W_le L1491W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1491Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1491Shape pshapes_len)
    L1491Shape hpos hfoldPS L1491Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1491Bank {x : Fin 6 → ℝ} (hx : x ∈ L1491Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1491TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1492 -/

def L1492Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1492Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1492Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1492Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1492Cert : NLICert6 := mkRad2Cert L1492Lo L1492Hi L1492Cq L1492Wq

def L1492W : Fin 6 → PInt := rad2W L1492Cert

theorem L1492W_le : ∀ i, (L1492Cert.wq i).toQ ≤ (L1492W i).toQ := rad2W_le _

theorem L1492W_nonneg : ∀ i, 0 ≤ (L1492Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1492Wq i).toQ := by fin_cases i <;> norm_num [L1492Wq, QR.toQ]
  exact h

theorem L1492Shape : L1492Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1492Hlo : ∀ i, ((L1492Lo i).toQ : ℝ) ≤ ((L1492Cq i).toQ : ℝ) := by
  intro i
  have h : (L1492Lo i).toQ ≤ (L1492Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1492Hhi : ∀ i, ((L1492Cq i).toQ : ℝ) ≤ ((L1492Hi i).toQ : ℝ) := by
  intro i
  have h : (L1492Cq i).toQ ≤ (L1492Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1492Hwlo : ∀ i, ((L1492Cq i).toQ : ℝ) - ((L1492Lo i).toQ : ℝ) ≤ ((L1492Wq i).toQ : ℝ) := by
  intro i
  have h : (L1492Cq i).toQ - (L1492Lo i).toQ ≤ (L1492Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1492Hwhi : ∀ i, ((L1492Hi i).toQ : ℝ) - ((L1492Cq i).toQ : ℝ) ≤ ((L1492Wq i).toQ : ℝ) := by
  intro i
  have h : (L1492Hi i).toQ - (L1492Cq i).toQ ≤ (L1492Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1492Ctx : NLCtx L1492Cert :=
  mkCtx L1492Cert L1492Hlo L1492Hhi L1492Hwlo L1492Hwhi

/-- **The packed terminal accepts `L1492`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1492Term : pCheckTerm L1492W L1492Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1492TermPos : ∀ x ∈ L1492Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1492Ctx) L1492W_le L1492W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1492Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1492Shape pshapes_len)
    L1492Shape hpos hfoldPS L1492Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1492Bank {x : Fin 6 → ℝ} (hx : x ∈ L1492Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1492TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1493 -/

def L1493Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1493Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1493Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1493Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1493Cert : NLICert6 := mkRad2Cert L1493Lo L1493Hi L1493Cq L1493Wq

def L1493W : Fin 6 → PInt := rad2W L1493Cert

theorem L1493W_le : ∀ i, (L1493Cert.wq i).toQ ≤ (L1493W i).toQ := rad2W_le _

theorem L1493W_nonneg : ∀ i, 0 ≤ (L1493Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1493Wq i).toQ := by fin_cases i <;> norm_num [L1493Wq, QR.toQ]
  exact h

theorem L1493Shape : L1493Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1493Hlo : ∀ i, ((L1493Lo i).toQ : ℝ) ≤ ((L1493Cq i).toQ : ℝ) := by
  intro i
  have h : (L1493Lo i).toQ ≤ (L1493Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1493Hhi : ∀ i, ((L1493Cq i).toQ : ℝ) ≤ ((L1493Hi i).toQ : ℝ) := by
  intro i
  have h : (L1493Cq i).toQ ≤ (L1493Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1493Hwlo : ∀ i, ((L1493Cq i).toQ : ℝ) - ((L1493Lo i).toQ : ℝ) ≤ ((L1493Wq i).toQ : ℝ) := by
  intro i
  have h : (L1493Cq i).toQ - (L1493Lo i).toQ ≤ (L1493Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1493Hwhi : ∀ i, ((L1493Hi i).toQ : ℝ) - ((L1493Cq i).toQ : ℝ) ≤ ((L1493Wq i).toQ : ℝ) := by
  intro i
  have h : (L1493Hi i).toQ - (L1493Cq i).toQ ≤ (L1493Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1493Ctx : NLCtx L1493Cert :=
  mkCtx L1493Cert L1493Hlo L1493Hhi L1493Hwlo L1493Hwhi

/-- **The packed terminal accepts `L1493`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1493Term : pCheckTerm L1493W L1493Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1493TermPos : ∀ x ∈ L1493Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1493Ctx) L1493W_le L1493W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1493Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1493Shape pshapes_len)
    L1493Shape hpos hfoldPS L1493Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1493Bank {x : Fin 6 → ℝ} (hx : x ∈ L1493Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1493TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1494 -/

def L1494Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1494Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1494Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1494Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1494Cert : NLICert6 := mkRad2Cert L1494Lo L1494Hi L1494Cq L1494Wq

def L1494W : Fin 6 → PInt := rad2W L1494Cert

theorem L1494W_le : ∀ i, (L1494Cert.wq i).toQ ≤ (L1494W i).toQ := rad2W_le _

theorem L1494W_nonneg : ∀ i, 0 ≤ (L1494Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1494Wq i).toQ := by fin_cases i <;> norm_num [L1494Wq, QR.toQ]
  exact h

theorem L1494Shape : L1494Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1494Hlo : ∀ i, ((L1494Lo i).toQ : ℝ) ≤ ((L1494Cq i).toQ : ℝ) := by
  intro i
  have h : (L1494Lo i).toQ ≤ (L1494Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1494Hhi : ∀ i, ((L1494Cq i).toQ : ℝ) ≤ ((L1494Hi i).toQ : ℝ) := by
  intro i
  have h : (L1494Cq i).toQ ≤ (L1494Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1494Hwlo : ∀ i, ((L1494Cq i).toQ : ℝ) - ((L1494Lo i).toQ : ℝ) ≤ ((L1494Wq i).toQ : ℝ) := by
  intro i
  have h : (L1494Cq i).toQ - (L1494Lo i).toQ ≤ (L1494Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1494Hwhi : ∀ i, ((L1494Hi i).toQ : ℝ) - ((L1494Cq i).toQ : ℝ) ≤ ((L1494Wq i).toQ : ℝ) := by
  intro i
  have h : (L1494Hi i).toQ - (L1494Cq i).toQ ≤ (L1494Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1494Ctx : NLCtx L1494Cert :=
  mkCtx L1494Cert L1494Hlo L1494Hhi L1494Hwlo L1494Hwhi

/-- **The packed terminal accepts `L1494`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1494Term : pCheckTerm L1494W L1494Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1494TermPos : ∀ x ∈ L1494Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1494Ctx) L1494W_le L1494W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1494Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1494Shape pshapes_len)
    L1494Shape hpos hfoldPS L1494Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1494Bank {x : Fin 6 → ℝ} (hx : x ∈ L1494Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1494TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1495 -/

def L1495Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1495Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1495Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1495Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1495Cert : NLICert6 := mkRad2Cert L1495Lo L1495Hi L1495Cq L1495Wq

def L1495W : Fin 6 → PInt := rad2W L1495Cert

theorem L1495W_le : ∀ i, (L1495Cert.wq i).toQ ≤ (L1495W i).toQ := rad2W_le _

theorem L1495W_nonneg : ∀ i, 0 ≤ (L1495Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1495Wq i).toQ := by fin_cases i <;> norm_num [L1495Wq, QR.toQ]
  exact h

theorem L1495Shape : L1495Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1495Hlo : ∀ i, ((L1495Lo i).toQ : ℝ) ≤ ((L1495Cq i).toQ : ℝ) := by
  intro i
  have h : (L1495Lo i).toQ ≤ (L1495Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1495Hhi : ∀ i, ((L1495Cq i).toQ : ℝ) ≤ ((L1495Hi i).toQ : ℝ) := by
  intro i
  have h : (L1495Cq i).toQ ≤ (L1495Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1495Hwlo : ∀ i, ((L1495Cq i).toQ : ℝ) - ((L1495Lo i).toQ : ℝ) ≤ ((L1495Wq i).toQ : ℝ) := by
  intro i
  have h : (L1495Cq i).toQ - (L1495Lo i).toQ ≤ (L1495Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1495Hwhi : ∀ i, ((L1495Hi i).toQ : ℝ) - ((L1495Cq i).toQ : ℝ) ≤ ((L1495Wq i).toQ : ℝ) := by
  intro i
  have h : (L1495Hi i).toQ - (L1495Cq i).toQ ≤ (L1495Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1495Ctx : NLCtx L1495Cert :=
  mkCtx L1495Cert L1495Hlo L1495Hhi L1495Hwlo L1495Hwhi

/-- **The packed terminal accepts `L1495`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1495Term : pCheckTerm L1495W L1495Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1495TermPos : ∀ x ∈ L1495Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1495Ctx) L1495W_le L1495W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1495Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1495Shape pshapes_len)
    L1495Shape hpos hfoldPS L1495Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1495Bank {x : Fin 6 → ℝ} (hx : x ∈ L1495Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1495TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1496 -/

def L1496Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1496Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1496Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1496Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1496Cert : NLICert6 := mkRad2Cert L1496Lo L1496Hi L1496Cq L1496Wq

def L1496W : Fin 6 → PInt := rad2W L1496Cert

theorem L1496W_le : ∀ i, (L1496Cert.wq i).toQ ≤ (L1496W i).toQ := rad2W_le _

theorem L1496W_nonneg : ∀ i, 0 ≤ (L1496Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1496Wq i).toQ := by fin_cases i <;> norm_num [L1496Wq, QR.toQ]
  exact h

theorem L1496Shape : L1496Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1496Hlo : ∀ i, ((L1496Lo i).toQ : ℝ) ≤ ((L1496Cq i).toQ : ℝ) := by
  intro i
  have h : (L1496Lo i).toQ ≤ (L1496Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1496Hhi : ∀ i, ((L1496Cq i).toQ : ℝ) ≤ ((L1496Hi i).toQ : ℝ) := by
  intro i
  have h : (L1496Cq i).toQ ≤ (L1496Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1496Hwlo : ∀ i, ((L1496Cq i).toQ : ℝ) - ((L1496Lo i).toQ : ℝ) ≤ ((L1496Wq i).toQ : ℝ) := by
  intro i
  have h : (L1496Cq i).toQ - (L1496Lo i).toQ ≤ (L1496Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1496Hwhi : ∀ i, ((L1496Hi i).toQ : ℝ) - ((L1496Cq i).toQ : ℝ) ≤ ((L1496Wq i).toQ : ℝ) := by
  intro i
  have h : (L1496Hi i).toQ - (L1496Cq i).toQ ≤ (L1496Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1496Ctx : NLCtx L1496Cert :=
  mkCtx L1496Cert L1496Hlo L1496Hhi L1496Hwlo L1496Hwhi

/-- **The packed terminal accepts `L1496`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1496Term : pCheckTerm L1496W L1496Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1496TermPos : ∀ x ∈ L1496Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1496Ctx) L1496W_le L1496W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1496Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1496Shape pshapes_len)
    L1496Shape hpos hfoldPS L1496Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1496Bank {x : Fin 6 → ℝ} (hx : x ∈ L1496Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1496TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1497 -/

def L1497Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1497Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1497Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1497Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1497Cert : NLICert6 := mkRad2Cert L1497Lo L1497Hi L1497Cq L1497Wq

def L1497W : Fin 6 → PInt := rad2W L1497Cert

theorem L1497W_le : ∀ i, (L1497Cert.wq i).toQ ≤ (L1497W i).toQ := rad2W_le _

theorem L1497W_nonneg : ∀ i, 0 ≤ (L1497Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1497Wq i).toQ := by fin_cases i <;> norm_num [L1497Wq, QR.toQ]
  exact h

theorem L1497Shape : L1497Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1497Hlo : ∀ i, ((L1497Lo i).toQ : ℝ) ≤ ((L1497Cq i).toQ : ℝ) := by
  intro i
  have h : (L1497Lo i).toQ ≤ (L1497Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1497Hhi : ∀ i, ((L1497Cq i).toQ : ℝ) ≤ ((L1497Hi i).toQ : ℝ) := by
  intro i
  have h : (L1497Cq i).toQ ≤ (L1497Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1497Hwlo : ∀ i, ((L1497Cq i).toQ : ℝ) - ((L1497Lo i).toQ : ℝ) ≤ ((L1497Wq i).toQ : ℝ) := by
  intro i
  have h : (L1497Cq i).toQ - (L1497Lo i).toQ ≤ (L1497Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1497Hwhi : ∀ i, ((L1497Hi i).toQ : ℝ) - ((L1497Cq i).toQ : ℝ) ≤ ((L1497Wq i).toQ : ℝ) := by
  intro i
  have h : (L1497Hi i).toQ - (L1497Cq i).toQ ≤ (L1497Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1497Ctx : NLCtx L1497Cert :=
  mkCtx L1497Cert L1497Hlo L1497Hhi L1497Hwlo L1497Hwhi

/-- **The packed terminal accepts `L1497`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1497Term : pCheckTerm L1497W L1497Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1497TermPos : ∀ x ∈ L1497Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1497Ctx) L1497W_le L1497W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1497Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1497Shape pshapes_len)
    L1497Shape hpos hfoldPS L1497Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1497Bank {x : Fin 6 → ℝ} (hx : x ∈ L1497Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1497TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1498 -/

def L1498Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1498Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1498Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1498Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1498Cert : NLICert6 := mkRad2Cert L1498Lo L1498Hi L1498Cq L1498Wq

def L1498W : Fin 6 → PInt := rad2W L1498Cert

theorem L1498W_le : ∀ i, (L1498Cert.wq i).toQ ≤ (L1498W i).toQ := rad2W_le _

theorem L1498W_nonneg : ∀ i, 0 ≤ (L1498Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1498Wq i).toQ := by fin_cases i <;> norm_num [L1498Wq, QR.toQ]
  exact h

theorem L1498Shape : L1498Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1498Hlo : ∀ i, ((L1498Lo i).toQ : ℝ) ≤ ((L1498Cq i).toQ : ℝ) := by
  intro i
  have h : (L1498Lo i).toQ ≤ (L1498Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1498Hhi : ∀ i, ((L1498Cq i).toQ : ℝ) ≤ ((L1498Hi i).toQ : ℝ) := by
  intro i
  have h : (L1498Cq i).toQ ≤ (L1498Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1498Hwlo : ∀ i, ((L1498Cq i).toQ : ℝ) - ((L1498Lo i).toQ : ℝ) ≤ ((L1498Wq i).toQ : ℝ) := by
  intro i
  have h : (L1498Cq i).toQ - (L1498Lo i).toQ ≤ (L1498Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1498Hwhi : ∀ i, ((L1498Hi i).toQ : ℝ) - ((L1498Cq i).toQ : ℝ) ≤ ((L1498Wq i).toQ : ℝ) := by
  intro i
  have h : (L1498Hi i).toQ - (L1498Cq i).toQ ≤ (L1498Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1498Ctx : NLCtx L1498Cert :=
  mkCtx L1498Cert L1498Hlo L1498Hhi L1498Hwlo L1498Hwhi

/-- **The packed terminal accepts `L1498`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1498Term : pCheckTerm L1498W L1498Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1498TermPos : ∀ x ∈ L1498Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1498Ctx) L1498W_le L1498W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1498Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1498Shape pshapes_len)
    L1498Shape hpos hfoldPS L1498Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1498Bank {x : Fin 6 → ℝ} (hx : x ∈ L1498Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1498TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1499 -/

def L1499Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1499Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1499Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1499Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1499Cert : NLICert6 := mkRad2Cert L1499Lo L1499Hi L1499Cq L1499Wq

def L1499W : Fin 6 → PInt := rad2W L1499Cert

theorem L1499W_le : ∀ i, (L1499Cert.wq i).toQ ≤ (L1499W i).toQ := rad2W_le _

theorem L1499W_nonneg : ∀ i, 0 ≤ (L1499Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1499Wq i).toQ := by fin_cases i <;> norm_num [L1499Wq, QR.toQ]
  exact h

theorem L1499Shape : L1499Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1499Hlo : ∀ i, ((L1499Lo i).toQ : ℝ) ≤ ((L1499Cq i).toQ : ℝ) := by
  intro i
  have h : (L1499Lo i).toQ ≤ (L1499Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1499Hhi : ∀ i, ((L1499Cq i).toQ : ℝ) ≤ ((L1499Hi i).toQ : ℝ) := by
  intro i
  have h : (L1499Cq i).toQ ≤ (L1499Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1499Hwlo : ∀ i, ((L1499Cq i).toQ : ℝ) - ((L1499Lo i).toQ : ℝ) ≤ ((L1499Wq i).toQ : ℝ) := by
  intro i
  have h : (L1499Cq i).toQ - (L1499Lo i).toQ ≤ (L1499Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1499Hwhi : ∀ i, ((L1499Hi i).toQ : ℝ) - ((L1499Cq i).toQ : ℝ) ≤ ((L1499Wq i).toQ : ℝ) := by
  intro i
  have h : (L1499Hi i).toQ - (L1499Cq i).toQ ≤ (L1499Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1499Ctx : NLCtx L1499Cert :=
  mkCtx L1499Cert L1499Hlo L1499Hhi L1499Hwlo L1499Hwhi

/-- **The packed terminal accepts `L1499`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1499Term : pCheckTerm L1499W L1499Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1499TermPos : ∀ x ∈ L1499Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1499Ctx) L1499W_le L1499W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1499Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1499Shape pshapes_len)
    L1499Shape hpos hfoldPS L1499Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1499Bank {x : Fin 6 → ℝ} (hx : x ∈ L1499Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1499TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1500 -/

def L1500Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1500Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1500Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1500Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1500Cert : NLICert6 := mkRad2Cert L1500Lo L1500Hi L1500Cq L1500Wq

def L1500W : Fin 6 → PInt := rad2W L1500Cert

theorem L1500W_le : ∀ i, (L1500Cert.wq i).toQ ≤ (L1500W i).toQ := rad2W_le _

theorem L1500W_nonneg : ∀ i, 0 ≤ (L1500Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1500Wq i).toQ := by fin_cases i <;> norm_num [L1500Wq, QR.toQ]
  exact h

theorem L1500Shape : L1500Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1500Hlo : ∀ i, ((L1500Lo i).toQ : ℝ) ≤ ((L1500Cq i).toQ : ℝ) := by
  intro i
  have h : (L1500Lo i).toQ ≤ (L1500Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1500Hhi : ∀ i, ((L1500Cq i).toQ : ℝ) ≤ ((L1500Hi i).toQ : ℝ) := by
  intro i
  have h : (L1500Cq i).toQ ≤ (L1500Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1500Hwlo : ∀ i, ((L1500Cq i).toQ : ℝ) - ((L1500Lo i).toQ : ℝ) ≤ ((L1500Wq i).toQ : ℝ) := by
  intro i
  have h : (L1500Cq i).toQ - (L1500Lo i).toQ ≤ (L1500Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1500Hwhi : ∀ i, ((L1500Hi i).toQ : ℝ) - ((L1500Cq i).toQ : ℝ) ≤ ((L1500Wq i).toQ : ℝ) := by
  intro i
  have h : (L1500Hi i).toQ - (L1500Cq i).toQ ≤ (L1500Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1500Ctx : NLCtx L1500Cert :=
  mkCtx L1500Cert L1500Hlo L1500Hhi L1500Hwlo L1500Hwhi

/-- **The packed terminal accepts `L1500`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1500Term : pCheckTerm L1500W L1500Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1500TermPos : ∀ x ∈ L1500Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1500Ctx) L1500W_le L1500W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1500Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1500Shape pshapes_len)
    L1500Shape hpos hfoldPS L1500Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1500Bank {x : Fin 6 → ℝ} (hx : x ∈ L1500Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1500TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1501 -/

def L1501Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1501Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1501Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1501Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1501Cert : NLICert6 := mkRad2Cert L1501Lo L1501Hi L1501Cq L1501Wq

def L1501W : Fin 6 → PInt := rad2W L1501Cert

theorem L1501W_le : ∀ i, (L1501Cert.wq i).toQ ≤ (L1501W i).toQ := rad2W_le _

theorem L1501W_nonneg : ∀ i, 0 ≤ (L1501Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1501Wq i).toQ := by fin_cases i <;> norm_num [L1501Wq, QR.toQ]
  exact h

theorem L1501Shape : L1501Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1501Hlo : ∀ i, ((L1501Lo i).toQ : ℝ) ≤ ((L1501Cq i).toQ : ℝ) := by
  intro i
  have h : (L1501Lo i).toQ ≤ (L1501Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1501Hhi : ∀ i, ((L1501Cq i).toQ : ℝ) ≤ ((L1501Hi i).toQ : ℝ) := by
  intro i
  have h : (L1501Cq i).toQ ≤ (L1501Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1501Hwlo : ∀ i, ((L1501Cq i).toQ : ℝ) - ((L1501Lo i).toQ : ℝ) ≤ ((L1501Wq i).toQ : ℝ) := by
  intro i
  have h : (L1501Cq i).toQ - (L1501Lo i).toQ ≤ (L1501Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1501Hwhi : ∀ i, ((L1501Hi i).toQ : ℝ) - ((L1501Cq i).toQ : ℝ) ≤ ((L1501Wq i).toQ : ℝ) := by
  intro i
  have h : (L1501Hi i).toQ - (L1501Cq i).toQ ≤ (L1501Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1501Ctx : NLCtx L1501Cert :=
  mkCtx L1501Cert L1501Hlo L1501Hhi L1501Hwlo L1501Hwhi

/-- **The packed terminal accepts `L1501`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1501Term : pCheckTerm L1501W L1501Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1501TermPos : ∀ x ∈ L1501Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1501Ctx) L1501W_le L1501W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1501Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1501Shape pshapes_len)
    L1501Shape hpos hfoldPS L1501Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1501Bank {x : Fin 6 → ℝ} (hx : x ∈ L1501Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1501TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1502 -/

def L1502Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1502Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1502Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1502Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1502Cert : NLICert6 := mkRad2Cert L1502Lo L1502Hi L1502Cq L1502Wq

def L1502W : Fin 6 → PInt := rad2W L1502Cert

theorem L1502W_le : ∀ i, (L1502Cert.wq i).toQ ≤ (L1502W i).toQ := rad2W_le _

theorem L1502W_nonneg : ∀ i, 0 ≤ (L1502Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1502Wq i).toQ := by fin_cases i <;> norm_num [L1502Wq, QR.toQ]
  exact h

theorem L1502Shape : L1502Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1502Hlo : ∀ i, ((L1502Lo i).toQ : ℝ) ≤ ((L1502Cq i).toQ : ℝ) := by
  intro i
  have h : (L1502Lo i).toQ ≤ (L1502Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1502Hhi : ∀ i, ((L1502Cq i).toQ : ℝ) ≤ ((L1502Hi i).toQ : ℝ) := by
  intro i
  have h : (L1502Cq i).toQ ≤ (L1502Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1502Hwlo : ∀ i, ((L1502Cq i).toQ : ℝ) - ((L1502Lo i).toQ : ℝ) ≤ ((L1502Wq i).toQ : ℝ) := by
  intro i
  have h : (L1502Cq i).toQ - (L1502Lo i).toQ ≤ (L1502Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1502Hwhi : ∀ i, ((L1502Hi i).toQ : ℝ) - ((L1502Cq i).toQ : ℝ) ≤ ((L1502Wq i).toQ : ℝ) := by
  intro i
  have h : (L1502Hi i).toQ - (L1502Cq i).toQ ≤ (L1502Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1502Ctx : NLCtx L1502Cert :=
  mkCtx L1502Cert L1502Hlo L1502Hhi L1502Hwlo L1502Hwhi

/-- **The packed terminal accepts `L1502`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1502Term : pCheckTerm L1502W L1502Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1502TermPos : ∀ x ∈ L1502Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1502Ctx) L1502W_le L1502W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1502Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1502Shape pshapes_len)
    L1502Shape hpos hfoldPS L1502Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1502Bank {x : Fin 6 → ℝ} (hx : x ∈ L1502Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1502TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1503 -/

def L1503Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1503Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1503Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1503Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1503Cert : NLICert6 := mkRad2Cert L1503Lo L1503Hi L1503Cq L1503Wq

def L1503W : Fin 6 → PInt := rad2W L1503Cert

theorem L1503W_le : ∀ i, (L1503Cert.wq i).toQ ≤ (L1503W i).toQ := rad2W_le _

theorem L1503W_nonneg : ∀ i, 0 ≤ (L1503Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1503Wq i).toQ := by fin_cases i <;> norm_num [L1503Wq, QR.toQ]
  exact h

theorem L1503Shape : L1503Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1503Hlo : ∀ i, ((L1503Lo i).toQ : ℝ) ≤ ((L1503Cq i).toQ : ℝ) := by
  intro i
  have h : (L1503Lo i).toQ ≤ (L1503Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1503Hhi : ∀ i, ((L1503Cq i).toQ : ℝ) ≤ ((L1503Hi i).toQ : ℝ) := by
  intro i
  have h : (L1503Cq i).toQ ≤ (L1503Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1503Hwlo : ∀ i, ((L1503Cq i).toQ : ℝ) - ((L1503Lo i).toQ : ℝ) ≤ ((L1503Wq i).toQ : ℝ) := by
  intro i
  have h : (L1503Cq i).toQ - (L1503Lo i).toQ ≤ (L1503Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1503Hwhi : ∀ i, ((L1503Hi i).toQ : ℝ) - ((L1503Cq i).toQ : ℝ) ≤ ((L1503Wq i).toQ : ℝ) := by
  intro i
  have h : (L1503Hi i).toQ - (L1503Cq i).toQ ≤ (L1503Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1503Ctx : NLCtx L1503Cert :=
  mkCtx L1503Cert L1503Hlo L1503Hhi L1503Hwlo L1503Hwhi

/-- **The packed terminal accepts `L1503`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1503Term : pCheckTerm L1503W L1503Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1503TermPos : ∀ x ∈ L1503Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1503Ctx) L1503W_le L1503W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1503Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1503Shape pshapes_len)
    L1503Shape hpos hfoldPS L1503Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1503Bank {x : Fin 6 → ℝ} (hx : x ∈ L1503Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1503TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
