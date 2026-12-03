/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_103 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1648 -/

def L1648Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1648Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1648Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1648Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1648Cert : NLICert6 := mkRad2Cert L1648Lo L1648Hi L1648Cq L1648Wq

def L1648W : Fin 6 → PInt := rad2W L1648Cert

theorem L1648W_le : ∀ i, (L1648Cert.wq i).toQ ≤ (L1648W i).toQ := rad2W_le _

theorem L1648W_nonneg : ∀ i, 0 ≤ (L1648Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1648Wq i).toQ := by fin_cases i <;> norm_num [L1648Wq, QR.toQ]
  exact h

theorem L1648Shape : L1648Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1648Hlo : ∀ i, ((L1648Lo i).toQ : ℝ) ≤ ((L1648Cq i).toQ : ℝ) := by
  intro i
  have h : (L1648Lo i).toQ ≤ (L1648Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1648Hhi : ∀ i, ((L1648Cq i).toQ : ℝ) ≤ ((L1648Hi i).toQ : ℝ) := by
  intro i
  have h : (L1648Cq i).toQ ≤ (L1648Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1648Hwlo : ∀ i, ((L1648Cq i).toQ : ℝ) - ((L1648Lo i).toQ : ℝ) ≤ ((L1648Wq i).toQ : ℝ) := by
  intro i
  have h : (L1648Cq i).toQ - (L1648Lo i).toQ ≤ (L1648Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1648Hwhi : ∀ i, ((L1648Hi i).toQ : ℝ) - ((L1648Cq i).toQ : ℝ) ≤ ((L1648Wq i).toQ : ℝ) := by
  intro i
  have h : (L1648Hi i).toQ - (L1648Cq i).toQ ≤ (L1648Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1648Ctx : NLCtx L1648Cert :=
  mkCtx L1648Cert L1648Hlo L1648Hhi L1648Hwlo L1648Hwhi

/-- **The packed terminal accepts `L1648`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1648Term : pCheckTerm L1648W L1648Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1648TermPos : ∀ x ∈ L1648Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1648Ctx) L1648W_le L1648W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1648Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1648Shape pshapes_len)
    L1648Shape hpos hfoldPS L1648Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1648Bank {x : Fin 6 → ℝ} (hx : x ∈ L1648Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1648TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1649 -/

def L1649Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1649Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1649Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1649Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1649Cert : NLICert6 := mkRad2Cert L1649Lo L1649Hi L1649Cq L1649Wq

def L1649W : Fin 6 → PInt := rad2W L1649Cert

theorem L1649W_le : ∀ i, (L1649Cert.wq i).toQ ≤ (L1649W i).toQ := rad2W_le _

theorem L1649W_nonneg : ∀ i, 0 ≤ (L1649Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1649Wq i).toQ := by fin_cases i <;> norm_num [L1649Wq, QR.toQ]
  exact h

theorem L1649Shape : L1649Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1649Hlo : ∀ i, ((L1649Lo i).toQ : ℝ) ≤ ((L1649Cq i).toQ : ℝ) := by
  intro i
  have h : (L1649Lo i).toQ ≤ (L1649Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1649Hhi : ∀ i, ((L1649Cq i).toQ : ℝ) ≤ ((L1649Hi i).toQ : ℝ) := by
  intro i
  have h : (L1649Cq i).toQ ≤ (L1649Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1649Hwlo : ∀ i, ((L1649Cq i).toQ : ℝ) - ((L1649Lo i).toQ : ℝ) ≤ ((L1649Wq i).toQ : ℝ) := by
  intro i
  have h : (L1649Cq i).toQ - (L1649Lo i).toQ ≤ (L1649Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1649Hwhi : ∀ i, ((L1649Hi i).toQ : ℝ) - ((L1649Cq i).toQ : ℝ) ≤ ((L1649Wq i).toQ : ℝ) := by
  intro i
  have h : (L1649Hi i).toQ - (L1649Cq i).toQ ≤ (L1649Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1649Ctx : NLCtx L1649Cert :=
  mkCtx L1649Cert L1649Hlo L1649Hhi L1649Hwlo L1649Hwhi

/-- **The packed terminal accepts `L1649`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1649Term : pCheckTerm L1649W L1649Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1649TermPos : ∀ x ∈ L1649Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1649Ctx) L1649W_le L1649W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1649Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1649Shape pshapes_len)
    L1649Shape hpos hfoldPS L1649Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1649Bank {x : Fin 6 → ℝ} (hx : x ∈ L1649Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1649TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1650 -/

def L1650Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1650Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1650Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1650Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1650Cert : NLICert6 := mkRad2Cert L1650Lo L1650Hi L1650Cq L1650Wq

def L1650W : Fin 6 → PInt := rad2W L1650Cert

theorem L1650W_le : ∀ i, (L1650Cert.wq i).toQ ≤ (L1650W i).toQ := rad2W_le _

theorem L1650W_nonneg : ∀ i, 0 ≤ (L1650Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1650Wq i).toQ := by fin_cases i <;> norm_num [L1650Wq, QR.toQ]
  exact h

theorem L1650Shape : L1650Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1650Hlo : ∀ i, ((L1650Lo i).toQ : ℝ) ≤ ((L1650Cq i).toQ : ℝ) := by
  intro i
  have h : (L1650Lo i).toQ ≤ (L1650Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1650Hhi : ∀ i, ((L1650Cq i).toQ : ℝ) ≤ ((L1650Hi i).toQ : ℝ) := by
  intro i
  have h : (L1650Cq i).toQ ≤ (L1650Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1650Hwlo : ∀ i, ((L1650Cq i).toQ : ℝ) - ((L1650Lo i).toQ : ℝ) ≤ ((L1650Wq i).toQ : ℝ) := by
  intro i
  have h : (L1650Cq i).toQ - (L1650Lo i).toQ ≤ (L1650Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1650Hwhi : ∀ i, ((L1650Hi i).toQ : ℝ) - ((L1650Cq i).toQ : ℝ) ≤ ((L1650Wq i).toQ : ℝ) := by
  intro i
  have h : (L1650Hi i).toQ - (L1650Cq i).toQ ≤ (L1650Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1650Ctx : NLCtx L1650Cert :=
  mkCtx L1650Cert L1650Hlo L1650Hhi L1650Hwlo L1650Hwhi

/-- **The packed terminal accepts `L1650`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1650Term : pCheckTerm L1650W L1650Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1650TermPos : ∀ x ∈ L1650Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1650Ctx) L1650W_le L1650W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1650Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1650Shape pshapes_len)
    L1650Shape hpos hfoldPS L1650Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1650Bank {x : Fin 6 → ℝ} (hx : x ∈ L1650Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1650TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1651 -/

def L1651Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1651Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1651Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1651Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1651Cert : NLICert6 := mkRad2Cert L1651Lo L1651Hi L1651Cq L1651Wq

def L1651W : Fin 6 → PInt := rad2W L1651Cert

theorem L1651W_le : ∀ i, (L1651Cert.wq i).toQ ≤ (L1651W i).toQ := rad2W_le _

theorem L1651W_nonneg : ∀ i, 0 ≤ (L1651Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1651Wq i).toQ := by fin_cases i <;> norm_num [L1651Wq, QR.toQ]
  exact h

theorem L1651Shape : L1651Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1651Hlo : ∀ i, ((L1651Lo i).toQ : ℝ) ≤ ((L1651Cq i).toQ : ℝ) := by
  intro i
  have h : (L1651Lo i).toQ ≤ (L1651Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1651Hhi : ∀ i, ((L1651Cq i).toQ : ℝ) ≤ ((L1651Hi i).toQ : ℝ) := by
  intro i
  have h : (L1651Cq i).toQ ≤ (L1651Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1651Hwlo : ∀ i, ((L1651Cq i).toQ : ℝ) - ((L1651Lo i).toQ : ℝ) ≤ ((L1651Wq i).toQ : ℝ) := by
  intro i
  have h : (L1651Cq i).toQ - (L1651Lo i).toQ ≤ (L1651Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1651Hwhi : ∀ i, ((L1651Hi i).toQ : ℝ) - ((L1651Cq i).toQ : ℝ) ≤ ((L1651Wq i).toQ : ℝ) := by
  intro i
  have h : (L1651Hi i).toQ - (L1651Cq i).toQ ≤ (L1651Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1651Ctx : NLCtx L1651Cert :=
  mkCtx L1651Cert L1651Hlo L1651Hhi L1651Hwlo L1651Hwhi

/-- **The packed terminal accepts `L1651`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1651Term : pCheckTerm L1651W L1651Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1651TermPos : ∀ x ∈ L1651Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1651Ctx) L1651W_le L1651W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1651Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1651Shape pshapes_len)
    L1651Shape hpos hfoldPS L1651Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1651Bank {x : Fin 6 → ℝ} (hx : x ∈ L1651Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1651TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1652 -/

def L1652Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1652Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1652Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1652Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1652Cert : NLICert6 := mkRad2Cert L1652Lo L1652Hi L1652Cq L1652Wq

def L1652W : Fin 6 → PInt := rad2W L1652Cert

theorem L1652W_le : ∀ i, (L1652Cert.wq i).toQ ≤ (L1652W i).toQ := rad2W_le _

theorem L1652W_nonneg : ∀ i, 0 ≤ (L1652Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1652Wq i).toQ := by fin_cases i <;> norm_num [L1652Wq, QR.toQ]
  exact h

theorem L1652Shape : L1652Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1652Hlo : ∀ i, ((L1652Lo i).toQ : ℝ) ≤ ((L1652Cq i).toQ : ℝ) := by
  intro i
  have h : (L1652Lo i).toQ ≤ (L1652Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1652Hhi : ∀ i, ((L1652Cq i).toQ : ℝ) ≤ ((L1652Hi i).toQ : ℝ) := by
  intro i
  have h : (L1652Cq i).toQ ≤ (L1652Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1652Hwlo : ∀ i, ((L1652Cq i).toQ : ℝ) - ((L1652Lo i).toQ : ℝ) ≤ ((L1652Wq i).toQ : ℝ) := by
  intro i
  have h : (L1652Cq i).toQ - (L1652Lo i).toQ ≤ (L1652Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1652Hwhi : ∀ i, ((L1652Hi i).toQ : ℝ) - ((L1652Cq i).toQ : ℝ) ≤ ((L1652Wq i).toQ : ℝ) := by
  intro i
  have h : (L1652Hi i).toQ - (L1652Cq i).toQ ≤ (L1652Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1652Ctx : NLCtx L1652Cert :=
  mkCtx L1652Cert L1652Hlo L1652Hhi L1652Hwlo L1652Hwhi

/-- **The packed terminal accepts `L1652`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1652Term : pCheckTerm L1652W L1652Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1652TermPos : ∀ x ∈ L1652Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1652Ctx) L1652W_le L1652W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1652Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1652Shape pshapes_len)
    L1652Shape hpos hfoldPS L1652Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1652Bank {x : Fin 6 → ℝ} (hx : x ∈ L1652Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1652TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1653 -/

def L1653Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1653Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1653Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1653Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1653Cert : NLICert6 := mkRad2Cert L1653Lo L1653Hi L1653Cq L1653Wq

def L1653W : Fin 6 → PInt := rad2W L1653Cert

theorem L1653W_le : ∀ i, (L1653Cert.wq i).toQ ≤ (L1653W i).toQ := rad2W_le _

theorem L1653W_nonneg : ∀ i, 0 ≤ (L1653Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1653Wq i).toQ := by fin_cases i <;> norm_num [L1653Wq, QR.toQ]
  exact h

theorem L1653Shape : L1653Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1653Hlo : ∀ i, ((L1653Lo i).toQ : ℝ) ≤ ((L1653Cq i).toQ : ℝ) := by
  intro i
  have h : (L1653Lo i).toQ ≤ (L1653Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1653Hhi : ∀ i, ((L1653Cq i).toQ : ℝ) ≤ ((L1653Hi i).toQ : ℝ) := by
  intro i
  have h : (L1653Cq i).toQ ≤ (L1653Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1653Hwlo : ∀ i, ((L1653Cq i).toQ : ℝ) - ((L1653Lo i).toQ : ℝ) ≤ ((L1653Wq i).toQ : ℝ) := by
  intro i
  have h : (L1653Cq i).toQ - (L1653Lo i).toQ ≤ (L1653Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1653Hwhi : ∀ i, ((L1653Hi i).toQ : ℝ) - ((L1653Cq i).toQ : ℝ) ≤ ((L1653Wq i).toQ : ℝ) := by
  intro i
  have h : (L1653Hi i).toQ - (L1653Cq i).toQ ≤ (L1653Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1653Ctx : NLCtx L1653Cert :=
  mkCtx L1653Cert L1653Hlo L1653Hhi L1653Hwlo L1653Hwhi

/-- **The packed terminal accepts `L1653`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1653Term : pCheckTerm L1653W L1653Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1653TermPos : ∀ x ∈ L1653Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1653Ctx) L1653W_le L1653W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1653Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1653Shape pshapes_len)
    L1653Shape hpos hfoldPS L1653Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1653Bank {x : Fin 6 → ℝ} (hx : x ∈ L1653Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1653TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1654 -/

def L1654Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1654Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1654Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1654Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1654Cert : NLICert6 := mkRad2Cert L1654Lo L1654Hi L1654Cq L1654Wq

def L1654W : Fin 6 → PInt := rad2W L1654Cert

theorem L1654W_le : ∀ i, (L1654Cert.wq i).toQ ≤ (L1654W i).toQ := rad2W_le _

theorem L1654W_nonneg : ∀ i, 0 ≤ (L1654Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1654Wq i).toQ := by fin_cases i <;> norm_num [L1654Wq, QR.toQ]
  exact h

theorem L1654Shape : L1654Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1654Hlo : ∀ i, ((L1654Lo i).toQ : ℝ) ≤ ((L1654Cq i).toQ : ℝ) := by
  intro i
  have h : (L1654Lo i).toQ ≤ (L1654Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1654Hhi : ∀ i, ((L1654Cq i).toQ : ℝ) ≤ ((L1654Hi i).toQ : ℝ) := by
  intro i
  have h : (L1654Cq i).toQ ≤ (L1654Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1654Hwlo : ∀ i, ((L1654Cq i).toQ : ℝ) - ((L1654Lo i).toQ : ℝ) ≤ ((L1654Wq i).toQ : ℝ) := by
  intro i
  have h : (L1654Cq i).toQ - (L1654Lo i).toQ ≤ (L1654Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1654Hwhi : ∀ i, ((L1654Hi i).toQ : ℝ) - ((L1654Cq i).toQ : ℝ) ≤ ((L1654Wq i).toQ : ℝ) := by
  intro i
  have h : (L1654Hi i).toQ - (L1654Cq i).toQ ≤ (L1654Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1654Ctx : NLCtx L1654Cert :=
  mkCtx L1654Cert L1654Hlo L1654Hhi L1654Hwlo L1654Hwhi

/-- **The packed terminal accepts `L1654`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1654Term : pCheckTerm L1654W L1654Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1654TermPos : ∀ x ∈ L1654Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1654Ctx) L1654W_le L1654W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1654Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1654Shape pshapes_len)
    L1654Shape hpos hfoldPS L1654Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1654Bank {x : Fin 6 → ℝ} (hx : x ∈ L1654Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1654TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1655 -/

def L1655Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1655Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1655Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1655Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1655Cert : NLICert6 := mkRad2Cert L1655Lo L1655Hi L1655Cq L1655Wq

def L1655W : Fin 6 → PInt := rad2W L1655Cert

theorem L1655W_le : ∀ i, (L1655Cert.wq i).toQ ≤ (L1655W i).toQ := rad2W_le _

theorem L1655W_nonneg : ∀ i, 0 ≤ (L1655Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1655Wq i).toQ := by fin_cases i <;> norm_num [L1655Wq, QR.toQ]
  exact h

theorem L1655Shape : L1655Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1655Hlo : ∀ i, ((L1655Lo i).toQ : ℝ) ≤ ((L1655Cq i).toQ : ℝ) := by
  intro i
  have h : (L1655Lo i).toQ ≤ (L1655Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1655Hhi : ∀ i, ((L1655Cq i).toQ : ℝ) ≤ ((L1655Hi i).toQ : ℝ) := by
  intro i
  have h : (L1655Cq i).toQ ≤ (L1655Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1655Hwlo : ∀ i, ((L1655Cq i).toQ : ℝ) - ((L1655Lo i).toQ : ℝ) ≤ ((L1655Wq i).toQ : ℝ) := by
  intro i
  have h : (L1655Cq i).toQ - (L1655Lo i).toQ ≤ (L1655Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1655Hwhi : ∀ i, ((L1655Hi i).toQ : ℝ) - ((L1655Cq i).toQ : ℝ) ≤ ((L1655Wq i).toQ : ℝ) := by
  intro i
  have h : (L1655Hi i).toQ - (L1655Cq i).toQ ≤ (L1655Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1655Ctx : NLCtx L1655Cert :=
  mkCtx L1655Cert L1655Hlo L1655Hhi L1655Hwlo L1655Hwhi

/-- **The packed terminal accepts `L1655`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1655Term : pCheckTerm L1655W L1655Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1655TermPos : ∀ x ∈ L1655Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1655Ctx) L1655W_le L1655W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1655Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1655Shape pshapes_len)
    L1655Shape hpos hfoldPS L1655Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1655Bank {x : Fin 6 → ℝ} (hx : x ∈ L1655Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1655TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1656 -/

def L1656Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1656Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1656Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1656Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1656Cert : NLICert6 := mkRad2Cert L1656Lo L1656Hi L1656Cq L1656Wq

def L1656W : Fin 6 → PInt := rad2W L1656Cert

theorem L1656W_le : ∀ i, (L1656Cert.wq i).toQ ≤ (L1656W i).toQ := rad2W_le _

theorem L1656W_nonneg : ∀ i, 0 ≤ (L1656Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1656Wq i).toQ := by fin_cases i <;> norm_num [L1656Wq, QR.toQ]
  exact h

theorem L1656Shape : L1656Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1656Hlo : ∀ i, ((L1656Lo i).toQ : ℝ) ≤ ((L1656Cq i).toQ : ℝ) := by
  intro i
  have h : (L1656Lo i).toQ ≤ (L1656Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1656Hhi : ∀ i, ((L1656Cq i).toQ : ℝ) ≤ ((L1656Hi i).toQ : ℝ) := by
  intro i
  have h : (L1656Cq i).toQ ≤ (L1656Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1656Hwlo : ∀ i, ((L1656Cq i).toQ : ℝ) - ((L1656Lo i).toQ : ℝ) ≤ ((L1656Wq i).toQ : ℝ) := by
  intro i
  have h : (L1656Cq i).toQ - (L1656Lo i).toQ ≤ (L1656Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1656Hwhi : ∀ i, ((L1656Hi i).toQ : ℝ) - ((L1656Cq i).toQ : ℝ) ≤ ((L1656Wq i).toQ : ℝ) := by
  intro i
  have h : (L1656Hi i).toQ - (L1656Cq i).toQ ≤ (L1656Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1656Ctx : NLCtx L1656Cert :=
  mkCtx L1656Cert L1656Hlo L1656Hhi L1656Hwlo L1656Hwhi

/-- **The packed terminal accepts `L1656`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1656Term : pCheckTerm L1656W L1656Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1656TermPos : ∀ x ∈ L1656Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1656Ctx) L1656W_le L1656W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1656Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1656Shape pshapes_len)
    L1656Shape hpos hfoldPS L1656Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1656Bank {x : Fin 6 → ℝ} (hx : x ∈ L1656Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1656TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1657 -/

def L1657Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1657Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1657Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1657Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1657Cert : NLICert6 := mkRad2Cert L1657Lo L1657Hi L1657Cq L1657Wq

def L1657W : Fin 6 → PInt := rad2W L1657Cert

theorem L1657W_le : ∀ i, (L1657Cert.wq i).toQ ≤ (L1657W i).toQ := rad2W_le _

theorem L1657W_nonneg : ∀ i, 0 ≤ (L1657Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1657Wq i).toQ := by fin_cases i <;> norm_num [L1657Wq, QR.toQ]
  exact h

theorem L1657Shape : L1657Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1657Hlo : ∀ i, ((L1657Lo i).toQ : ℝ) ≤ ((L1657Cq i).toQ : ℝ) := by
  intro i
  have h : (L1657Lo i).toQ ≤ (L1657Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1657Hhi : ∀ i, ((L1657Cq i).toQ : ℝ) ≤ ((L1657Hi i).toQ : ℝ) := by
  intro i
  have h : (L1657Cq i).toQ ≤ (L1657Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1657Hwlo : ∀ i, ((L1657Cq i).toQ : ℝ) - ((L1657Lo i).toQ : ℝ) ≤ ((L1657Wq i).toQ : ℝ) := by
  intro i
  have h : (L1657Cq i).toQ - (L1657Lo i).toQ ≤ (L1657Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1657Hwhi : ∀ i, ((L1657Hi i).toQ : ℝ) - ((L1657Cq i).toQ : ℝ) ≤ ((L1657Wq i).toQ : ℝ) := by
  intro i
  have h : (L1657Hi i).toQ - (L1657Cq i).toQ ≤ (L1657Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1657Ctx : NLCtx L1657Cert :=
  mkCtx L1657Cert L1657Hlo L1657Hhi L1657Hwlo L1657Hwhi

/-- **The packed terminal accepts `L1657`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1657Term : pCheckTerm L1657W L1657Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1657TermPos : ∀ x ∈ L1657Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1657Ctx) L1657W_le L1657W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1657Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1657Shape pshapes_len)
    L1657Shape hpos hfoldPS L1657Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1657Bank {x : Fin 6 → ℝ} (hx : x ∈ L1657Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1657TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1658 -/

def L1658Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1658Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1658Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1658Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1658Cert : NLICert6 := mkRad2Cert L1658Lo L1658Hi L1658Cq L1658Wq

def L1658W : Fin 6 → PInt := rad2W L1658Cert

theorem L1658W_le : ∀ i, (L1658Cert.wq i).toQ ≤ (L1658W i).toQ := rad2W_le _

theorem L1658W_nonneg : ∀ i, 0 ≤ (L1658Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1658Wq i).toQ := by fin_cases i <;> norm_num [L1658Wq, QR.toQ]
  exact h

theorem L1658Shape : L1658Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1658Hlo : ∀ i, ((L1658Lo i).toQ : ℝ) ≤ ((L1658Cq i).toQ : ℝ) := by
  intro i
  have h : (L1658Lo i).toQ ≤ (L1658Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1658Hhi : ∀ i, ((L1658Cq i).toQ : ℝ) ≤ ((L1658Hi i).toQ : ℝ) := by
  intro i
  have h : (L1658Cq i).toQ ≤ (L1658Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1658Hwlo : ∀ i, ((L1658Cq i).toQ : ℝ) - ((L1658Lo i).toQ : ℝ) ≤ ((L1658Wq i).toQ : ℝ) := by
  intro i
  have h : (L1658Cq i).toQ - (L1658Lo i).toQ ≤ (L1658Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1658Hwhi : ∀ i, ((L1658Hi i).toQ : ℝ) - ((L1658Cq i).toQ : ℝ) ≤ ((L1658Wq i).toQ : ℝ) := by
  intro i
  have h : (L1658Hi i).toQ - (L1658Cq i).toQ ≤ (L1658Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1658Ctx : NLCtx L1658Cert :=
  mkCtx L1658Cert L1658Hlo L1658Hhi L1658Hwlo L1658Hwhi

/-- **The packed terminal accepts `L1658`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1658Term : pCheckTerm L1658W L1658Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1658TermPos : ∀ x ∈ L1658Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1658Ctx) L1658W_le L1658W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1658Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1658Shape pshapes_len)
    L1658Shape hpos hfoldPS L1658Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1658Bank {x : Fin 6 → ℝ} (hx : x ∈ L1658Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1658TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1659 -/

def L1659Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1659Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1659Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1659Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1659Cert : NLICert6 := mkRad2Cert L1659Lo L1659Hi L1659Cq L1659Wq

def L1659W : Fin 6 → PInt := rad2W L1659Cert

theorem L1659W_le : ∀ i, (L1659Cert.wq i).toQ ≤ (L1659W i).toQ := rad2W_le _

theorem L1659W_nonneg : ∀ i, 0 ≤ (L1659Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1659Wq i).toQ := by fin_cases i <;> norm_num [L1659Wq, QR.toQ]
  exact h

theorem L1659Shape : L1659Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1659Hlo : ∀ i, ((L1659Lo i).toQ : ℝ) ≤ ((L1659Cq i).toQ : ℝ) := by
  intro i
  have h : (L1659Lo i).toQ ≤ (L1659Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1659Hhi : ∀ i, ((L1659Cq i).toQ : ℝ) ≤ ((L1659Hi i).toQ : ℝ) := by
  intro i
  have h : (L1659Cq i).toQ ≤ (L1659Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1659Hwlo : ∀ i, ((L1659Cq i).toQ : ℝ) - ((L1659Lo i).toQ : ℝ) ≤ ((L1659Wq i).toQ : ℝ) := by
  intro i
  have h : (L1659Cq i).toQ - (L1659Lo i).toQ ≤ (L1659Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1659Hwhi : ∀ i, ((L1659Hi i).toQ : ℝ) - ((L1659Cq i).toQ : ℝ) ≤ ((L1659Wq i).toQ : ℝ) := by
  intro i
  have h : (L1659Hi i).toQ - (L1659Cq i).toQ ≤ (L1659Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1659Ctx : NLCtx L1659Cert :=
  mkCtx L1659Cert L1659Hlo L1659Hhi L1659Hwlo L1659Hwhi

/-- **The packed terminal accepts `L1659`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1659Term : pCheckTerm L1659W L1659Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1659TermPos : ∀ x ∈ L1659Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1659Ctx) L1659W_le L1659W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1659Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1659Shape pshapes_len)
    L1659Shape hpos hfoldPS L1659Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1659Bank {x : Fin 6 → ℝ} (hx : x ∈ L1659Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1659TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1660 -/

def L1660Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1660Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1660Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1660Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1660Cert : NLICert6 := mkRad2Cert L1660Lo L1660Hi L1660Cq L1660Wq

def L1660W : Fin 6 → PInt := rad2W L1660Cert

theorem L1660W_le : ∀ i, (L1660Cert.wq i).toQ ≤ (L1660W i).toQ := rad2W_le _

theorem L1660W_nonneg : ∀ i, 0 ≤ (L1660Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1660Wq i).toQ := by fin_cases i <;> norm_num [L1660Wq, QR.toQ]
  exact h

theorem L1660Shape : L1660Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1660Hlo : ∀ i, ((L1660Lo i).toQ : ℝ) ≤ ((L1660Cq i).toQ : ℝ) := by
  intro i
  have h : (L1660Lo i).toQ ≤ (L1660Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1660Hhi : ∀ i, ((L1660Cq i).toQ : ℝ) ≤ ((L1660Hi i).toQ : ℝ) := by
  intro i
  have h : (L1660Cq i).toQ ≤ (L1660Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1660Hwlo : ∀ i, ((L1660Cq i).toQ : ℝ) - ((L1660Lo i).toQ : ℝ) ≤ ((L1660Wq i).toQ : ℝ) := by
  intro i
  have h : (L1660Cq i).toQ - (L1660Lo i).toQ ≤ (L1660Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1660Hwhi : ∀ i, ((L1660Hi i).toQ : ℝ) - ((L1660Cq i).toQ : ℝ) ≤ ((L1660Wq i).toQ : ℝ) := by
  intro i
  have h : (L1660Hi i).toQ - (L1660Cq i).toQ ≤ (L1660Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1660Ctx : NLCtx L1660Cert :=
  mkCtx L1660Cert L1660Hlo L1660Hhi L1660Hwlo L1660Hwhi

/-- **The packed terminal accepts `L1660`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1660Term : pCheckTerm L1660W L1660Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1660TermPos : ∀ x ∈ L1660Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1660Ctx) L1660W_le L1660W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1660Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1660Shape pshapes_len)
    L1660Shape hpos hfoldPS L1660Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1660Bank {x : Fin 6 → ℝ} (hx : x ∈ L1660Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1660TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1661 -/

def L1661Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1661Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1661Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1661Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1661Cert : NLICert6 := mkRad2Cert L1661Lo L1661Hi L1661Cq L1661Wq

def L1661W : Fin 6 → PInt := rad2W L1661Cert

theorem L1661W_le : ∀ i, (L1661Cert.wq i).toQ ≤ (L1661W i).toQ := rad2W_le _

theorem L1661W_nonneg : ∀ i, 0 ≤ (L1661Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1661Wq i).toQ := by fin_cases i <;> norm_num [L1661Wq, QR.toQ]
  exact h

theorem L1661Shape : L1661Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1661Hlo : ∀ i, ((L1661Lo i).toQ : ℝ) ≤ ((L1661Cq i).toQ : ℝ) := by
  intro i
  have h : (L1661Lo i).toQ ≤ (L1661Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1661Hhi : ∀ i, ((L1661Cq i).toQ : ℝ) ≤ ((L1661Hi i).toQ : ℝ) := by
  intro i
  have h : (L1661Cq i).toQ ≤ (L1661Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1661Hwlo : ∀ i, ((L1661Cq i).toQ : ℝ) - ((L1661Lo i).toQ : ℝ) ≤ ((L1661Wq i).toQ : ℝ) := by
  intro i
  have h : (L1661Cq i).toQ - (L1661Lo i).toQ ≤ (L1661Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1661Hwhi : ∀ i, ((L1661Hi i).toQ : ℝ) - ((L1661Cq i).toQ : ℝ) ≤ ((L1661Wq i).toQ : ℝ) := by
  intro i
  have h : (L1661Hi i).toQ - (L1661Cq i).toQ ≤ (L1661Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1661Ctx : NLCtx L1661Cert :=
  mkCtx L1661Cert L1661Hlo L1661Hhi L1661Hwlo L1661Hwhi

/-- **The packed terminal accepts `L1661`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1661Term : pCheckTerm L1661W L1661Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1661TermPos : ∀ x ∈ L1661Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1661Ctx) L1661W_le L1661W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1661Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1661Shape pshapes_len)
    L1661Shape hpos hfoldPS L1661Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1661Bank {x : Fin 6 → ℝ} (hx : x ∈ L1661Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1661TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1662 -/

def L1662Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1662Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1662Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1662Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1662Cert : NLICert6 := mkRad2Cert L1662Lo L1662Hi L1662Cq L1662Wq

def L1662W : Fin 6 → PInt := rad2W L1662Cert

theorem L1662W_le : ∀ i, (L1662Cert.wq i).toQ ≤ (L1662W i).toQ := rad2W_le _

theorem L1662W_nonneg : ∀ i, 0 ≤ (L1662Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1662Wq i).toQ := by fin_cases i <;> norm_num [L1662Wq, QR.toQ]
  exact h

theorem L1662Shape : L1662Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1662Hlo : ∀ i, ((L1662Lo i).toQ : ℝ) ≤ ((L1662Cq i).toQ : ℝ) := by
  intro i
  have h : (L1662Lo i).toQ ≤ (L1662Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1662Hhi : ∀ i, ((L1662Cq i).toQ : ℝ) ≤ ((L1662Hi i).toQ : ℝ) := by
  intro i
  have h : (L1662Cq i).toQ ≤ (L1662Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1662Hwlo : ∀ i, ((L1662Cq i).toQ : ℝ) - ((L1662Lo i).toQ : ℝ) ≤ ((L1662Wq i).toQ : ℝ) := by
  intro i
  have h : (L1662Cq i).toQ - (L1662Lo i).toQ ≤ (L1662Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1662Hwhi : ∀ i, ((L1662Hi i).toQ : ℝ) - ((L1662Cq i).toQ : ℝ) ≤ ((L1662Wq i).toQ : ℝ) := by
  intro i
  have h : (L1662Hi i).toQ - (L1662Cq i).toQ ≤ (L1662Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1662Ctx : NLCtx L1662Cert :=
  mkCtx L1662Cert L1662Hlo L1662Hhi L1662Hwlo L1662Hwhi

/-- **The packed terminal accepts `L1662`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1662Term : pCheckTerm L1662W L1662Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1662TermPos : ∀ x ∈ L1662Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1662Ctx) L1662W_le L1662W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1662Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1662Shape pshapes_len)
    L1662Shape hpos hfoldPS L1662Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1662Bank {x : Fin 6 → ℝ} (hx : x ∈ L1662Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1662TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1663 -/

def L1663Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1663Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1663Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1663Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1663Cert : NLICert6 := mkRad2Cert L1663Lo L1663Hi L1663Cq L1663Wq

def L1663W : Fin 6 → PInt := rad2W L1663Cert

theorem L1663W_le : ∀ i, (L1663Cert.wq i).toQ ≤ (L1663W i).toQ := rad2W_le _

theorem L1663W_nonneg : ∀ i, 0 ≤ (L1663Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1663Wq i).toQ := by fin_cases i <;> norm_num [L1663Wq, QR.toQ]
  exact h

theorem L1663Shape : L1663Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1663Hlo : ∀ i, ((L1663Lo i).toQ : ℝ) ≤ ((L1663Cq i).toQ : ℝ) := by
  intro i
  have h : (L1663Lo i).toQ ≤ (L1663Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1663Hhi : ∀ i, ((L1663Cq i).toQ : ℝ) ≤ ((L1663Hi i).toQ : ℝ) := by
  intro i
  have h : (L1663Cq i).toQ ≤ (L1663Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1663Hwlo : ∀ i, ((L1663Cq i).toQ : ℝ) - ((L1663Lo i).toQ : ℝ) ≤ ((L1663Wq i).toQ : ℝ) := by
  intro i
  have h : (L1663Cq i).toQ - (L1663Lo i).toQ ≤ (L1663Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1663Hwhi : ∀ i, ((L1663Hi i).toQ : ℝ) - ((L1663Cq i).toQ : ℝ) ≤ ((L1663Wq i).toQ : ℝ) := by
  intro i
  have h : (L1663Hi i).toQ - (L1663Cq i).toQ ≤ (L1663Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1663Ctx : NLCtx L1663Cert :=
  mkCtx L1663Cert L1663Hlo L1663Hhi L1663Hwlo L1663Hwhi

/-- **The packed terminal accepts `L1663`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1663Term : pCheckTerm L1663W L1663Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1663TermPos : ∀ x ∈ L1663Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1663Ctx) L1663W_le L1663W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1663Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1663Shape pshapes_len)
    L1663Shape hpos hfoldPS L1663Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1663Bank {x : Fin 6 → ℝ} (hx : x ∈ L1663Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1663TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
