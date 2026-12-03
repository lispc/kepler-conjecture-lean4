/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_228 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3648 -/

def L3648Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3648Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3648Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3648Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3648Cert : NLICert6 := mkRad2Cert L3648Lo L3648Hi L3648Cq L3648Wq

def L3648W : Fin 6 → PInt := rad2W L3648Cert

theorem L3648W_le : ∀ i, (L3648Cert.wq i).toQ ≤ (L3648W i).toQ := rad2W_le _

theorem L3648W_nonneg : ∀ i, 0 ≤ (L3648Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3648Wq i).toQ := by fin_cases i <;> norm_num [L3648Wq, QR.toQ]
  exact h

theorem L3648Shape : L3648Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3648Hlo : ∀ i, ((L3648Lo i).toQ : ℝ) ≤ ((L3648Cq i).toQ : ℝ) := by
  intro i
  have h : (L3648Lo i).toQ ≤ (L3648Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3648Hhi : ∀ i, ((L3648Cq i).toQ : ℝ) ≤ ((L3648Hi i).toQ : ℝ) := by
  intro i
  have h : (L3648Cq i).toQ ≤ (L3648Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3648Hwlo : ∀ i, ((L3648Cq i).toQ : ℝ) - ((L3648Lo i).toQ : ℝ) ≤ ((L3648Wq i).toQ : ℝ) := by
  intro i
  have h : (L3648Cq i).toQ - (L3648Lo i).toQ ≤ (L3648Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3648Hwhi : ∀ i, ((L3648Hi i).toQ : ℝ) - ((L3648Cq i).toQ : ℝ) ≤ ((L3648Wq i).toQ : ℝ) := by
  intro i
  have h : (L3648Hi i).toQ - (L3648Cq i).toQ ≤ (L3648Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3648Ctx : NLCtx L3648Cert :=
  mkCtx L3648Cert L3648Hlo L3648Hhi L3648Hwlo L3648Hwhi

/-- **The packed terminal accepts `L3648`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3648Term : pCheckTerm L3648W L3648Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3648TermPos : ∀ x ∈ L3648Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3648Ctx) L3648W_le L3648W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3648Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3648Shape pshapes_len)
    L3648Shape hpos hfoldPS L3648Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3648Bank {x : Fin 6 → ℝ} (hx : x ∈ L3648Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3648TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3649 -/

def L3649Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3649Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3649Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3649Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3649Cert : NLICert6 := mkRad2Cert L3649Lo L3649Hi L3649Cq L3649Wq

def L3649W : Fin 6 → PInt := rad2W L3649Cert

theorem L3649W_le : ∀ i, (L3649Cert.wq i).toQ ≤ (L3649W i).toQ := rad2W_le _

theorem L3649W_nonneg : ∀ i, 0 ≤ (L3649Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3649Wq i).toQ := by fin_cases i <;> norm_num [L3649Wq, QR.toQ]
  exact h

theorem L3649Shape : L3649Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3649Hlo : ∀ i, ((L3649Lo i).toQ : ℝ) ≤ ((L3649Cq i).toQ : ℝ) := by
  intro i
  have h : (L3649Lo i).toQ ≤ (L3649Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3649Hhi : ∀ i, ((L3649Cq i).toQ : ℝ) ≤ ((L3649Hi i).toQ : ℝ) := by
  intro i
  have h : (L3649Cq i).toQ ≤ (L3649Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3649Hwlo : ∀ i, ((L3649Cq i).toQ : ℝ) - ((L3649Lo i).toQ : ℝ) ≤ ((L3649Wq i).toQ : ℝ) := by
  intro i
  have h : (L3649Cq i).toQ - (L3649Lo i).toQ ≤ (L3649Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3649Hwhi : ∀ i, ((L3649Hi i).toQ : ℝ) - ((L3649Cq i).toQ : ℝ) ≤ ((L3649Wq i).toQ : ℝ) := by
  intro i
  have h : (L3649Hi i).toQ - (L3649Cq i).toQ ≤ (L3649Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3649Ctx : NLCtx L3649Cert :=
  mkCtx L3649Cert L3649Hlo L3649Hhi L3649Hwlo L3649Hwhi

/-- **The packed terminal accepts `L3649`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3649Term : pCheckTerm L3649W L3649Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3649TermPos : ∀ x ∈ L3649Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3649Ctx) L3649W_le L3649W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3649Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3649Shape pshapes_len)
    L3649Shape hpos hfoldPS L3649Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3649Bank {x : Fin 6 → ℝ} (hx : x ∈ L3649Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3649TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3650 -/

def L3650Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3650Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3650Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3650Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3650Cert : NLICert6 := mkRad2Cert L3650Lo L3650Hi L3650Cq L3650Wq

def L3650W : Fin 6 → PInt := rad2W L3650Cert

theorem L3650W_le : ∀ i, (L3650Cert.wq i).toQ ≤ (L3650W i).toQ := rad2W_le _

theorem L3650W_nonneg : ∀ i, 0 ≤ (L3650Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3650Wq i).toQ := by fin_cases i <;> norm_num [L3650Wq, QR.toQ]
  exact h

theorem L3650Shape : L3650Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3650Hlo : ∀ i, ((L3650Lo i).toQ : ℝ) ≤ ((L3650Cq i).toQ : ℝ) := by
  intro i
  have h : (L3650Lo i).toQ ≤ (L3650Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3650Hhi : ∀ i, ((L3650Cq i).toQ : ℝ) ≤ ((L3650Hi i).toQ : ℝ) := by
  intro i
  have h : (L3650Cq i).toQ ≤ (L3650Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3650Hwlo : ∀ i, ((L3650Cq i).toQ : ℝ) - ((L3650Lo i).toQ : ℝ) ≤ ((L3650Wq i).toQ : ℝ) := by
  intro i
  have h : (L3650Cq i).toQ - (L3650Lo i).toQ ≤ (L3650Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3650Hwhi : ∀ i, ((L3650Hi i).toQ : ℝ) - ((L3650Cq i).toQ : ℝ) ≤ ((L3650Wq i).toQ : ℝ) := by
  intro i
  have h : (L3650Hi i).toQ - (L3650Cq i).toQ ≤ (L3650Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3650Ctx : NLCtx L3650Cert :=
  mkCtx L3650Cert L3650Hlo L3650Hhi L3650Hwlo L3650Hwhi

/-- **The packed terminal accepts `L3650`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3650Term : pCheckTerm L3650W L3650Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3650TermPos : ∀ x ∈ L3650Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3650Ctx) L3650W_le L3650W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3650Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3650Shape pshapes_len)
    L3650Shape hpos hfoldPS L3650Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3650Bank {x : Fin 6 → ℝ} (hx : x ∈ L3650Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3650TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3651 -/

def L3651Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3651Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3651Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3651Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3651Cert : NLICert6 := mkRad2Cert L3651Lo L3651Hi L3651Cq L3651Wq

def L3651W : Fin 6 → PInt := rad2W L3651Cert

theorem L3651W_le : ∀ i, (L3651Cert.wq i).toQ ≤ (L3651W i).toQ := rad2W_le _

theorem L3651W_nonneg : ∀ i, 0 ≤ (L3651Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3651Wq i).toQ := by fin_cases i <;> norm_num [L3651Wq, QR.toQ]
  exact h

theorem L3651Shape : L3651Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3651Hlo : ∀ i, ((L3651Lo i).toQ : ℝ) ≤ ((L3651Cq i).toQ : ℝ) := by
  intro i
  have h : (L3651Lo i).toQ ≤ (L3651Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3651Hhi : ∀ i, ((L3651Cq i).toQ : ℝ) ≤ ((L3651Hi i).toQ : ℝ) := by
  intro i
  have h : (L3651Cq i).toQ ≤ (L3651Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3651Hwlo : ∀ i, ((L3651Cq i).toQ : ℝ) - ((L3651Lo i).toQ : ℝ) ≤ ((L3651Wq i).toQ : ℝ) := by
  intro i
  have h : (L3651Cq i).toQ - (L3651Lo i).toQ ≤ (L3651Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3651Hwhi : ∀ i, ((L3651Hi i).toQ : ℝ) - ((L3651Cq i).toQ : ℝ) ≤ ((L3651Wq i).toQ : ℝ) := by
  intro i
  have h : (L3651Hi i).toQ - (L3651Cq i).toQ ≤ (L3651Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3651Ctx : NLCtx L3651Cert :=
  mkCtx L3651Cert L3651Hlo L3651Hhi L3651Hwlo L3651Hwhi

/-- **The packed terminal accepts `L3651`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3651Term : pCheckTerm L3651W L3651Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3651TermPos : ∀ x ∈ L3651Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3651Ctx) L3651W_le L3651W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3651Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3651Shape pshapes_len)
    L3651Shape hpos hfoldPS L3651Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3651Bank {x : Fin 6 → ℝ} (hx : x ∈ L3651Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3651TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3652 -/

def L3652Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3652Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3652Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3652Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3652Cert : NLICert6 := mkRad2Cert L3652Lo L3652Hi L3652Cq L3652Wq

def L3652W : Fin 6 → PInt := rad2W L3652Cert

theorem L3652W_le : ∀ i, (L3652Cert.wq i).toQ ≤ (L3652W i).toQ := rad2W_le _

theorem L3652W_nonneg : ∀ i, 0 ≤ (L3652Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3652Wq i).toQ := by fin_cases i <;> norm_num [L3652Wq, QR.toQ]
  exact h

theorem L3652Shape : L3652Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3652Hlo : ∀ i, ((L3652Lo i).toQ : ℝ) ≤ ((L3652Cq i).toQ : ℝ) := by
  intro i
  have h : (L3652Lo i).toQ ≤ (L3652Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3652Hhi : ∀ i, ((L3652Cq i).toQ : ℝ) ≤ ((L3652Hi i).toQ : ℝ) := by
  intro i
  have h : (L3652Cq i).toQ ≤ (L3652Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3652Hwlo : ∀ i, ((L3652Cq i).toQ : ℝ) - ((L3652Lo i).toQ : ℝ) ≤ ((L3652Wq i).toQ : ℝ) := by
  intro i
  have h : (L3652Cq i).toQ - (L3652Lo i).toQ ≤ (L3652Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3652Hwhi : ∀ i, ((L3652Hi i).toQ : ℝ) - ((L3652Cq i).toQ : ℝ) ≤ ((L3652Wq i).toQ : ℝ) := by
  intro i
  have h : (L3652Hi i).toQ - (L3652Cq i).toQ ≤ (L3652Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3652Ctx : NLCtx L3652Cert :=
  mkCtx L3652Cert L3652Hlo L3652Hhi L3652Hwlo L3652Hwhi

/-- **The packed terminal accepts `L3652`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3652Term : pCheckTerm L3652W L3652Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3652TermPos : ∀ x ∈ L3652Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3652Ctx) L3652W_le L3652W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3652Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3652Shape pshapes_len)
    L3652Shape hpos hfoldPS L3652Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3652Bank {x : Fin 6 → ℝ} (hx : x ∈ L3652Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3652TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3653 -/

def L3653Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3653Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3653Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3653Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3653Cert : NLICert6 := mkRad2Cert L3653Lo L3653Hi L3653Cq L3653Wq

def L3653W : Fin 6 → PInt := rad2W L3653Cert

theorem L3653W_le : ∀ i, (L3653Cert.wq i).toQ ≤ (L3653W i).toQ := rad2W_le _

theorem L3653W_nonneg : ∀ i, 0 ≤ (L3653Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3653Wq i).toQ := by fin_cases i <;> norm_num [L3653Wq, QR.toQ]
  exact h

theorem L3653Shape : L3653Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3653Hlo : ∀ i, ((L3653Lo i).toQ : ℝ) ≤ ((L3653Cq i).toQ : ℝ) := by
  intro i
  have h : (L3653Lo i).toQ ≤ (L3653Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3653Hhi : ∀ i, ((L3653Cq i).toQ : ℝ) ≤ ((L3653Hi i).toQ : ℝ) := by
  intro i
  have h : (L3653Cq i).toQ ≤ (L3653Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3653Hwlo : ∀ i, ((L3653Cq i).toQ : ℝ) - ((L3653Lo i).toQ : ℝ) ≤ ((L3653Wq i).toQ : ℝ) := by
  intro i
  have h : (L3653Cq i).toQ - (L3653Lo i).toQ ≤ (L3653Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3653Hwhi : ∀ i, ((L3653Hi i).toQ : ℝ) - ((L3653Cq i).toQ : ℝ) ≤ ((L3653Wq i).toQ : ℝ) := by
  intro i
  have h : (L3653Hi i).toQ - (L3653Cq i).toQ ≤ (L3653Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3653Ctx : NLCtx L3653Cert :=
  mkCtx L3653Cert L3653Hlo L3653Hhi L3653Hwlo L3653Hwhi

/-- **The packed terminal accepts `L3653`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3653Term : pCheckTerm L3653W L3653Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3653TermPos : ∀ x ∈ L3653Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3653Ctx) L3653W_le L3653W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3653Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3653Shape pshapes_len)
    L3653Shape hpos hfoldPS L3653Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3653Bank {x : Fin 6 → ℝ} (hx : x ∈ L3653Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3653TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3654 -/

def L3654Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3654Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3654Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3654Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3654Cert : NLICert6 := mkRad2Cert L3654Lo L3654Hi L3654Cq L3654Wq

def L3654W : Fin 6 → PInt := rad2W L3654Cert

theorem L3654W_le : ∀ i, (L3654Cert.wq i).toQ ≤ (L3654W i).toQ := rad2W_le _

theorem L3654W_nonneg : ∀ i, 0 ≤ (L3654Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3654Wq i).toQ := by fin_cases i <;> norm_num [L3654Wq, QR.toQ]
  exact h

theorem L3654Shape : L3654Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3654Hlo : ∀ i, ((L3654Lo i).toQ : ℝ) ≤ ((L3654Cq i).toQ : ℝ) := by
  intro i
  have h : (L3654Lo i).toQ ≤ (L3654Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3654Hhi : ∀ i, ((L3654Cq i).toQ : ℝ) ≤ ((L3654Hi i).toQ : ℝ) := by
  intro i
  have h : (L3654Cq i).toQ ≤ (L3654Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3654Hwlo : ∀ i, ((L3654Cq i).toQ : ℝ) - ((L3654Lo i).toQ : ℝ) ≤ ((L3654Wq i).toQ : ℝ) := by
  intro i
  have h : (L3654Cq i).toQ - (L3654Lo i).toQ ≤ (L3654Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3654Hwhi : ∀ i, ((L3654Hi i).toQ : ℝ) - ((L3654Cq i).toQ : ℝ) ≤ ((L3654Wq i).toQ : ℝ) := by
  intro i
  have h : (L3654Hi i).toQ - (L3654Cq i).toQ ≤ (L3654Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3654Ctx : NLCtx L3654Cert :=
  mkCtx L3654Cert L3654Hlo L3654Hhi L3654Hwlo L3654Hwhi

/-- **The packed terminal accepts `L3654`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3654Term : pCheckTerm L3654W L3654Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3654TermPos : ∀ x ∈ L3654Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3654Ctx) L3654W_le L3654W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3654Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3654Shape pshapes_len)
    L3654Shape hpos hfoldPS L3654Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3654Bank {x : Fin 6 → ℝ} (hx : x ∈ L3654Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3654TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3655 -/

def L3655Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3655Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3655Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3655Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3655Cert : NLICert6 := mkRad2Cert L3655Lo L3655Hi L3655Cq L3655Wq

def L3655W : Fin 6 → PInt := rad2W L3655Cert

theorem L3655W_le : ∀ i, (L3655Cert.wq i).toQ ≤ (L3655W i).toQ := rad2W_le _

theorem L3655W_nonneg : ∀ i, 0 ≤ (L3655Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3655Wq i).toQ := by fin_cases i <;> norm_num [L3655Wq, QR.toQ]
  exact h

theorem L3655Shape : L3655Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3655Hlo : ∀ i, ((L3655Lo i).toQ : ℝ) ≤ ((L3655Cq i).toQ : ℝ) := by
  intro i
  have h : (L3655Lo i).toQ ≤ (L3655Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3655Hhi : ∀ i, ((L3655Cq i).toQ : ℝ) ≤ ((L3655Hi i).toQ : ℝ) := by
  intro i
  have h : (L3655Cq i).toQ ≤ (L3655Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3655Hwlo : ∀ i, ((L3655Cq i).toQ : ℝ) - ((L3655Lo i).toQ : ℝ) ≤ ((L3655Wq i).toQ : ℝ) := by
  intro i
  have h : (L3655Cq i).toQ - (L3655Lo i).toQ ≤ (L3655Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3655Hwhi : ∀ i, ((L3655Hi i).toQ : ℝ) - ((L3655Cq i).toQ : ℝ) ≤ ((L3655Wq i).toQ : ℝ) := by
  intro i
  have h : (L3655Hi i).toQ - (L3655Cq i).toQ ≤ (L3655Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3655Ctx : NLCtx L3655Cert :=
  mkCtx L3655Cert L3655Hlo L3655Hhi L3655Hwlo L3655Hwhi

/-- **The packed terminal accepts `L3655`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3655Term : pCheckTerm L3655W L3655Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3655TermPos : ∀ x ∈ L3655Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3655Ctx) L3655W_le L3655W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3655Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3655Shape pshapes_len)
    L3655Shape hpos hfoldPS L3655Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3655Bank {x : Fin 6 → ℝ} (hx : x ∈ L3655Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3655TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3656 -/

def L3656Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3656Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3656Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3656Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3656Cert : NLICert6 := mkRad2Cert L3656Lo L3656Hi L3656Cq L3656Wq

def L3656W : Fin 6 → PInt := rad2W L3656Cert

theorem L3656W_le : ∀ i, (L3656Cert.wq i).toQ ≤ (L3656W i).toQ := rad2W_le _

theorem L3656W_nonneg : ∀ i, 0 ≤ (L3656Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3656Wq i).toQ := by fin_cases i <;> norm_num [L3656Wq, QR.toQ]
  exact h

theorem L3656Shape : L3656Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3656Hlo : ∀ i, ((L3656Lo i).toQ : ℝ) ≤ ((L3656Cq i).toQ : ℝ) := by
  intro i
  have h : (L3656Lo i).toQ ≤ (L3656Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3656Hhi : ∀ i, ((L3656Cq i).toQ : ℝ) ≤ ((L3656Hi i).toQ : ℝ) := by
  intro i
  have h : (L3656Cq i).toQ ≤ (L3656Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3656Hwlo : ∀ i, ((L3656Cq i).toQ : ℝ) - ((L3656Lo i).toQ : ℝ) ≤ ((L3656Wq i).toQ : ℝ) := by
  intro i
  have h : (L3656Cq i).toQ - (L3656Lo i).toQ ≤ (L3656Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3656Hwhi : ∀ i, ((L3656Hi i).toQ : ℝ) - ((L3656Cq i).toQ : ℝ) ≤ ((L3656Wq i).toQ : ℝ) := by
  intro i
  have h : (L3656Hi i).toQ - (L3656Cq i).toQ ≤ (L3656Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3656Ctx : NLCtx L3656Cert :=
  mkCtx L3656Cert L3656Hlo L3656Hhi L3656Hwlo L3656Hwhi

/-- **The packed terminal accepts `L3656`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3656Term : pCheckTerm L3656W L3656Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3656TermPos : ∀ x ∈ L3656Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3656Ctx) L3656W_le L3656W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3656Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3656Shape pshapes_len)
    L3656Shape hpos hfoldPS L3656Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3656Bank {x : Fin 6 → ℝ} (hx : x ∈ L3656Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3656TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3657 -/

def L3657Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3657Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3657Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3657Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3657Cert : NLICert6 := mkRad2Cert L3657Lo L3657Hi L3657Cq L3657Wq

def L3657W : Fin 6 → PInt := rad2W L3657Cert

theorem L3657W_le : ∀ i, (L3657Cert.wq i).toQ ≤ (L3657W i).toQ := rad2W_le _

theorem L3657W_nonneg : ∀ i, 0 ≤ (L3657Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3657Wq i).toQ := by fin_cases i <;> norm_num [L3657Wq, QR.toQ]
  exact h

theorem L3657Shape : L3657Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3657Hlo : ∀ i, ((L3657Lo i).toQ : ℝ) ≤ ((L3657Cq i).toQ : ℝ) := by
  intro i
  have h : (L3657Lo i).toQ ≤ (L3657Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3657Hhi : ∀ i, ((L3657Cq i).toQ : ℝ) ≤ ((L3657Hi i).toQ : ℝ) := by
  intro i
  have h : (L3657Cq i).toQ ≤ (L3657Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3657Hwlo : ∀ i, ((L3657Cq i).toQ : ℝ) - ((L3657Lo i).toQ : ℝ) ≤ ((L3657Wq i).toQ : ℝ) := by
  intro i
  have h : (L3657Cq i).toQ - (L3657Lo i).toQ ≤ (L3657Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3657Hwhi : ∀ i, ((L3657Hi i).toQ : ℝ) - ((L3657Cq i).toQ : ℝ) ≤ ((L3657Wq i).toQ : ℝ) := by
  intro i
  have h : (L3657Hi i).toQ - (L3657Cq i).toQ ≤ (L3657Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3657Ctx : NLCtx L3657Cert :=
  mkCtx L3657Cert L3657Hlo L3657Hhi L3657Hwlo L3657Hwhi

/-- **The packed terminal accepts `L3657`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3657Term : pCheckTerm L3657W L3657Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3657TermPos : ∀ x ∈ L3657Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3657Ctx) L3657W_le L3657W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3657Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3657Shape pshapes_len)
    L3657Shape hpos hfoldPS L3657Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3657Bank {x : Fin 6 → ℝ} (hx : x ∈ L3657Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3657TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3658 -/

def L3658Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3658Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3658Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3658Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3658Cert : NLICert6 := mkRad2Cert L3658Lo L3658Hi L3658Cq L3658Wq

def L3658W : Fin 6 → PInt := rad2W L3658Cert

theorem L3658W_le : ∀ i, (L3658Cert.wq i).toQ ≤ (L3658W i).toQ := rad2W_le _

theorem L3658W_nonneg : ∀ i, 0 ≤ (L3658Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3658Wq i).toQ := by fin_cases i <;> norm_num [L3658Wq, QR.toQ]
  exact h

theorem L3658Shape : L3658Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3658Hlo : ∀ i, ((L3658Lo i).toQ : ℝ) ≤ ((L3658Cq i).toQ : ℝ) := by
  intro i
  have h : (L3658Lo i).toQ ≤ (L3658Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3658Hhi : ∀ i, ((L3658Cq i).toQ : ℝ) ≤ ((L3658Hi i).toQ : ℝ) := by
  intro i
  have h : (L3658Cq i).toQ ≤ (L3658Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3658Hwlo : ∀ i, ((L3658Cq i).toQ : ℝ) - ((L3658Lo i).toQ : ℝ) ≤ ((L3658Wq i).toQ : ℝ) := by
  intro i
  have h : (L3658Cq i).toQ - (L3658Lo i).toQ ≤ (L3658Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3658Hwhi : ∀ i, ((L3658Hi i).toQ : ℝ) - ((L3658Cq i).toQ : ℝ) ≤ ((L3658Wq i).toQ : ℝ) := by
  intro i
  have h : (L3658Hi i).toQ - (L3658Cq i).toQ ≤ (L3658Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3658Ctx : NLCtx L3658Cert :=
  mkCtx L3658Cert L3658Hlo L3658Hhi L3658Hwlo L3658Hwhi

/-- **The packed terminal accepts `L3658`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3658Term : pCheckTerm L3658W L3658Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3658TermPos : ∀ x ∈ L3658Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3658Ctx) L3658W_le L3658W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3658Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3658Shape pshapes_len)
    L3658Shape hpos hfoldPS L3658Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3658Bank {x : Fin 6 → ℝ} (hx : x ∈ L3658Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3658TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3659 -/

def L3659Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3659Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3659Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3659Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3659Cert : NLICert6 := mkRad2Cert L3659Lo L3659Hi L3659Cq L3659Wq

def L3659W : Fin 6 → PInt := rad2W L3659Cert

theorem L3659W_le : ∀ i, (L3659Cert.wq i).toQ ≤ (L3659W i).toQ := rad2W_le _

theorem L3659W_nonneg : ∀ i, 0 ≤ (L3659Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3659Wq i).toQ := by fin_cases i <;> norm_num [L3659Wq, QR.toQ]
  exact h

theorem L3659Shape : L3659Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3659Hlo : ∀ i, ((L3659Lo i).toQ : ℝ) ≤ ((L3659Cq i).toQ : ℝ) := by
  intro i
  have h : (L3659Lo i).toQ ≤ (L3659Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3659Hhi : ∀ i, ((L3659Cq i).toQ : ℝ) ≤ ((L3659Hi i).toQ : ℝ) := by
  intro i
  have h : (L3659Cq i).toQ ≤ (L3659Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3659Hwlo : ∀ i, ((L3659Cq i).toQ : ℝ) - ((L3659Lo i).toQ : ℝ) ≤ ((L3659Wq i).toQ : ℝ) := by
  intro i
  have h : (L3659Cq i).toQ - (L3659Lo i).toQ ≤ (L3659Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3659Hwhi : ∀ i, ((L3659Hi i).toQ : ℝ) - ((L3659Cq i).toQ : ℝ) ≤ ((L3659Wq i).toQ : ℝ) := by
  intro i
  have h : (L3659Hi i).toQ - (L3659Cq i).toQ ≤ (L3659Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3659Ctx : NLCtx L3659Cert :=
  mkCtx L3659Cert L3659Hlo L3659Hhi L3659Hwlo L3659Hwhi

/-- **The packed terminal accepts `L3659`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3659Term : pCheckTerm L3659W L3659Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3659TermPos : ∀ x ∈ L3659Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3659Ctx) L3659W_le L3659W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3659Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3659Shape pshapes_len)
    L3659Shape hpos hfoldPS L3659Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3659Bank {x : Fin 6 → ℝ} (hx : x ∈ L3659Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3659TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3660 -/

def L3660Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3660Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3660Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3660Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3660Cert : NLICert6 := mkRad2Cert L3660Lo L3660Hi L3660Cq L3660Wq

def L3660W : Fin 6 → PInt := rad2W L3660Cert

theorem L3660W_le : ∀ i, (L3660Cert.wq i).toQ ≤ (L3660W i).toQ := rad2W_le _

theorem L3660W_nonneg : ∀ i, 0 ≤ (L3660Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3660Wq i).toQ := by fin_cases i <;> norm_num [L3660Wq, QR.toQ]
  exact h

theorem L3660Shape : L3660Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3660Hlo : ∀ i, ((L3660Lo i).toQ : ℝ) ≤ ((L3660Cq i).toQ : ℝ) := by
  intro i
  have h : (L3660Lo i).toQ ≤ (L3660Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3660Hhi : ∀ i, ((L3660Cq i).toQ : ℝ) ≤ ((L3660Hi i).toQ : ℝ) := by
  intro i
  have h : (L3660Cq i).toQ ≤ (L3660Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3660Hwlo : ∀ i, ((L3660Cq i).toQ : ℝ) - ((L3660Lo i).toQ : ℝ) ≤ ((L3660Wq i).toQ : ℝ) := by
  intro i
  have h : (L3660Cq i).toQ - (L3660Lo i).toQ ≤ (L3660Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3660Hwhi : ∀ i, ((L3660Hi i).toQ : ℝ) - ((L3660Cq i).toQ : ℝ) ≤ ((L3660Wq i).toQ : ℝ) := by
  intro i
  have h : (L3660Hi i).toQ - (L3660Cq i).toQ ≤ (L3660Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3660Ctx : NLCtx L3660Cert :=
  mkCtx L3660Cert L3660Hlo L3660Hhi L3660Hwlo L3660Hwhi

/-- **The packed terminal accepts `L3660`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3660Term : pCheckTerm L3660W L3660Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3660TermPos : ∀ x ∈ L3660Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3660Ctx) L3660W_le L3660W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3660Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3660Shape pshapes_len)
    L3660Shape hpos hfoldPS L3660Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3660Bank {x : Fin 6 → ℝ} (hx : x ∈ L3660Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3660TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3661 -/

def L3661Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3661Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3661Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3661Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3661Cert : NLICert6 := mkRad2Cert L3661Lo L3661Hi L3661Cq L3661Wq

def L3661W : Fin 6 → PInt := rad2W L3661Cert

theorem L3661W_le : ∀ i, (L3661Cert.wq i).toQ ≤ (L3661W i).toQ := rad2W_le _

theorem L3661W_nonneg : ∀ i, 0 ≤ (L3661Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3661Wq i).toQ := by fin_cases i <;> norm_num [L3661Wq, QR.toQ]
  exact h

theorem L3661Shape : L3661Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3661Hlo : ∀ i, ((L3661Lo i).toQ : ℝ) ≤ ((L3661Cq i).toQ : ℝ) := by
  intro i
  have h : (L3661Lo i).toQ ≤ (L3661Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3661Hhi : ∀ i, ((L3661Cq i).toQ : ℝ) ≤ ((L3661Hi i).toQ : ℝ) := by
  intro i
  have h : (L3661Cq i).toQ ≤ (L3661Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3661Hwlo : ∀ i, ((L3661Cq i).toQ : ℝ) - ((L3661Lo i).toQ : ℝ) ≤ ((L3661Wq i).toQ : ℝ) := by
  intro i
  have h : (L3661Cq i).toQ - (L3661Lo i).toQ ≤ (L3661Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3661Hwhi : ∀ i, ((L3661Hi i).toQ : ℝ) - ((L3661Cq i).toQ : ℝ) ≤ ((L3661Wq i).toQ : ℝ) := by
  intro i
  have h : (L3661Hi i).toQ - (L3661Cq i).toQ ≤ (L3661Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3661Ctx : NLCtx L3661Cert :=
  mkCtx L3661Cert L3661Hlo L3661Hhi L3661Hwlo L3661Hwhi

/-- **The packed terminal accepts `L3661`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3661Term : pCheckTerm L3661W L3661Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3661TermPos : ∀ x ∈ L3661Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3661Ctx) L3661W_le L3661W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3661Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3661Shape pshapes_len)
    L3661Shape hpos hfoldPS L3661Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3661Bank {x : Fin 6 → ℝ} (hx : x ∈ L3661Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3661TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3662 -/

def L3662Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3662Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3662Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3662Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3662Cert : NLICert6 := mkRad2Cert L3662Lo L3662Hi L3662Cq L3662Wq

def L3662W : Fin 6 → PInt := rad2W L3662Cert

theorem L3662W_le : ∀ i, (L3662Cert.wq i).toQ ≤ (L3662W i).toQ := rad2W_le _

theorem L3662W_nonneg : ∀ i, 0 ≤ (L3662Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3662Wq i).toQ := by fin_cases i <;> norm_num [L3662Wq, QR.toQ]
  exact h

theorem L3662Shape : L3662Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3662Hlo : ∀ i, ((L3662Lo i).toQ : ℝ) ≤ ((L3662Cq i).toQ : ℝ) := by
  intro i
  have h : (L3662Lo i).toQ ≤ (L3662Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3662Hhi : ∀ i, ((L3662Cq i).toQ : ℝ) ≤ ((L3662Hi i).toQ : ℝ) := by
  intro i
  have h : (L3662Cq i).toQ ≤ (L3662Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3662Hwlo : ∀ i, ((L3662Cq i).toQ : ℝ) - ((L3662Lo i).toQ : ℝ) ≤ ((L3662Wq i).toQ : ℝ) := by
  intro i
  have h : (L3662Cq i).toQ - (L3662Lo i).toQ ≤ (L3662Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3662Hwhi : ∀ i, ((L3662Hi i).toQ : ℝ) - ((L3662Cq i).toQ : ℝ) ≤ ((L3662Wq i).toQ : ℝ) := by
  intro i
  have h : (L3662Hi i).toQ - (L3662Cq i).toQ ≤ (L3662Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3662Ctx : NLCtx L3662Cert :=
  mkCtx L3662Cert L3662Hlo L3662Hhi L3662Hwlo L3662Hwhi

/-- **The packed terminal accepts `L3662`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3662Term : pCheckTerm L3662W L3662Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3662TermPos : ∀ x ∈ L3662Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3662Ctx) L3662W_le L3662W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3662Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3662Shape pshapes_len)
    L3662Shape hpos hfoldPS L3662Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3662Bank {x : Fin 6 → ℝ} (hx : x ∈ L3662Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3662TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3663 -/

def L3663Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3663Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3663Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3663Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3663Cert : NLICert6 := mkRad2Cert L3663Lo L3663Hi L3663Cq L3663Wq

def L3663W : Fin 6 → PInt := rad2W L3663Cert

theorem L3663W_le : ∀ i, (L3663Cert.wq i).toQ ≤ (L3663W i).toQ := rad2W_le _

theorem L3663W_nonneg : ∀ i, 0 ≤ (L3663Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3663Wq i).toQ := by fin_cases i <;> norm_num [L3663Wq, QR.toQ]
  exact h

theorem L3663Shape : L3663Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3663Hlo : ∀ i, ((L3663Lo i).toQ : ℝ) ≤ ((L3663Cq i).toQ : ℝ) := by
  intro i
  have h : (L3663Lo i).toQ ≤ (L3663Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3663Hhi : ∀ i, ((L3663Cq i).toQ : ℝ) ≤ ((L3663Hi i).toQ : ℝ) := by
  intro i
  have h : (L3663Cq i).toQ ≤ (L3663Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3663Hwlo : ∀ i, ((L3663Cq i).toQ : ℝ) - ((L3663Lo i).toQ : ℝ) ≤ ((L3663Wq i).toQ : ℝ) := by
  intro i
  have h : (L3663Cq i).toQ - (L3663Lo i).toQ ≤ (L3663Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3663Hwhi : ∀ i, ((L3663Hi i).toQ : ℝ) - ((L3663Cq i).toQ : ℝ) ≤ ((L3663Wq i).toQ : ℝ) := by
  intro i
  have h : (L3663Hi i).toQ - (L3663Cq i).toQ ≤ (L3663Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3663Ctx : NLCtx L3663Cert :=
  mkCtx L3663Cert L3663Hlo L3663Hhi L3663Hwlo L3663Hwhi

/-- **The packed terminal accepts `L3663`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3663Term : pCheckTerm L3663W L3663Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3663TermPos : ∀ x ∈ L3663Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3663Ctx) L3663W_le L3663W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3663Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3663Shape pshapes_len)
    L3663Shape hpos hfoldPS L3663Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3663Bank {x : Fin 6 → ℝ} (hx : x ∈ L3663Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3663TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
