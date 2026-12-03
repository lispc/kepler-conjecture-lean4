/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_085 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1360 -/

def L1360Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1360Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L1360Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(426073 : Int), 199999⟩]
def L1360Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1360Cert : NLICert6 := mkRad2Cert L1360Lo L1360Hi L1360Cq L1360Wq

def L1360W : Fin 6 → PInt := rad2W L1360Cert

theorem L1360W_le : ∀ i, (L1360Cert.wq i).toQ ≤ (L1360W i).toQ := rad2W_le _

theorem L1360W_nonneg : ∀ i, 0 ≤ (L1360Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1360Wq i).toQ := by fin_cases i <;> norm_num [L1360Wq, QR.toQ]
  exact h

theorem L1360Shape : L1360Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1360Hlo : ∀ i, ((L1360Lo i).toQ : ℝ) ≤ ((L1360Cq i).toQ : ℝ) := by
  intro i
  have h : (L1360Lo i).toQ ≤ (L1360Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1360Hhi : ∀ i, ((L1360Cq i).toQ : ℝ) ≤ ((L1360Hi i).toQ : ℝ) := by
  intro i
  have h : (L1360Cq i).toQ ≤ (L1360Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1360Hwlo : ∀ i, ((L1360Cq i).toQ : ℝ) - ((L1360Lo i).toQ : ℝ) ≤ ((L1360Wq i).toQ : ℝ) := by
  intro i
  have h : (L1360Cq i).toQ - (L1360Lo i).toQ ≤ (L1360Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1360Hwhi : ∀ i, ((L1360Hi i).toQ : ℝ) - ((L1360Cq i).toQ : ℝ) ≤ ((L1360Wq i).toQ : ℝ) := by
  intro i
  have h : (L1360Hi i).toQ - (L1360Cq i).toQ ≤ (L1360Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1360Ctx : NLCtx L1360Cert :=
  mkCtx L1360Cert L1360Hlo L1360Hhi L1360Hwlo L1360Hwhi

/-- **The packed terminal accepts `L1360`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1360Term : pCheckTerm L1360W L1360Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1360TermPos : ∀ x ∈ L1360Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1360Ctx) L1360W_le L1360W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1360Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1360Shape pshapes_len)
    L1360Shape hpos hfoldPS L1360Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1360Bank {x : Fin 6 → ℝ} (hx : x ∈ L1360Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1360TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1361 -/

def L1361Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(42897 : Int), 19999⟩]
def L1361Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1361Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(431867 : Int), 199999⟩]
def L1361Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1361Cert : NLICert6 := mkRad2Cert L1361Lo L1361Hi L1361Cq L1361Wq

def L1361W : Fin 6 → PInt := rad2W L1361Cert

theorem L1361W_le : ∀ i, (L1361Cert.wq i).toQ ≤ (L1361W i).toQ := rad2W_le _

theorem L1361W_nonneg : ∀ i, 0 ≤ (L1361Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1361Wq i).toQ := by fin_cases i <;> norm_num [L1361Wq, QR.toQ]
  exact h

theorem L1361Shape : L1361Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1361Hlo : ∀ i, ((L1361Lo i).toQ : ℝ) ≤ ((L1361Cq i).toQ : ℝ) := by
  intro i
  have h : (L1361Lo i).toQ ≤ (L1361Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1361Hhi : ∀ i, ((L1361Cq i).toQ : ℝ) ≤ ((L1361Hi i).toQ : ℝ) := by
  intro i
  have h : (L1361Cq i).toQ ≤ (L1361Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1361Hwlo : ∀ i, ((L1361Cq i).toQ : ℝ) - ((L1361Lo i).toQ : ℝ) ≤ ((L1361Wq i).toQ : ℝ) := by
  intro i
  have h : (L1361Cq i).toQ - (L1361Lo i).toQ ≤ (L1361Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1361Hwhi : ∀ i, ((L1361Hi i).toQ : ℝ) - ((L1361Cq i).toQ : ℝ) ≤ ((L1361Wq i).toQ : ℝ) := by
  intro i
  have h : (L1361Hi i).toQ - (L1361Cq i).toQ ≤ (L1361Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1361Ctx : NLCtx L1361Cert :=
  mkCtx L1361Cert L1361Hlo L1361Hhi L1361Hwlo L1361Hwhi

/-- **The packed terminal accepts `L1361`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1361Term : pCheckTerm L1361W L1361Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1361TermPos : ∀ x ∈ L1361Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1361Ctx) L1361W_le L1361W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1361Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1361Shape pshapes_len)
    L1361Shape hpos hfoldPS L1361Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1361Bank {x : Fin 6 → ℝ} (hx : x ∈ L1361Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1361TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1362 -/

def L1362Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1362Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1362Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1362Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1362Cert : NLICert6 := mkRad2Cert L1362Lo L1362Hi L1362Cq L1362Wq

def L1362W : Fin 6 → PInt := rad2W L1362Cert

theorem L1362W_le : ∀ i, (L1362Cert.wq i).toQ ≤ (L1362W i).toQ := rad2W_le _

theorem L1362W_nonneg : ∀ i, 0 ≤ (L1362Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1362Wq i).toQ := by fin_cases i <;> norm_num [L1362Wq, QR.toQ]
  exact h

theorem L1362Shape : L1362Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1362Hlo : ∀ i, ((L1362Lo i).toQ : ℝ) ≤ ((L1362Cq i).toQ : ℝ) := by
  intro i
  have h : (L1362Lo i).toQ ≤ (L1362Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1362Hhi : ∀ i, ((L1362Cq i).toQ : ℝ) ≤ ((L1362Hi i).toQ : ℝ) := by
  intro i
  have h : (L1362Cq i).toQ ≤ (L1362Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1362Hwlo : ∀ i, ((L1362Cq i).toQ : ℝ) - ((L1362Lo i).toQ : ℝ) ≤ ((L1362Wq i).toQ : ℝ) := by
  intro i
  have h : (L1362Cq i).toQ - (L1362Lo i).toQ ≤ (L1362Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1362Hwhi : ∀ i, ((L1362Hi i).toQ : ℝ) - ((L1362Cq i).toQ : ℝ) ≤ ((L1362Wq i).toQ : ℝ) := by
  intro i
  have h : (L1362Hi i).toQ - (L1362Cq i).toQ ≤ (L1362Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1362Ctx : NLCtx L1362Cert :=
  mkCtx L1362Cert L1362Hlo L1362Hhi L1362Hwlo L1362Hwhi

/-- **The packed terminal accepts `L1362`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1362Term : pCheckTerm L1362W L1362Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1362TermPos : ∀ x ∈ L1362Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1362Ctx) L1362W_le L1362W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1362Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1362Shape pshapes_len)
    L1362Shape hpos hfoldPS L1362Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1362Bank {x : Fin 6 → ℝ} (hx : x ∈ L1362Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1362TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1363 -/

def L1363Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1363Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1363Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1363Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1363Cert : NLICert6 := mkRad2Cert L1363Lo L1363Hi L1363Cq L1363Wq

def L1363W : Fin 6 → PInt := rad2W L1363Cert

theorem L1363W_le : ∀ i, (L1363Cert.wq i).toQ ≤ (L1363W i).toQ := rad2W_le _

theorem L1363W_nonneg : ∀ i, 0 ≤ (L1363Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1363Wq i).toQ := by fin_cases i <;> norm_num [L1363Wq, QR.toQ]
  exact h

theorem L1363Shape : L1363Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1363Hlo : ∀ i, ((L1363Lo i).toQ : ℝ) ≤ ((L1363Cq i).toQ : ℝ) := by
  intro i
  have h : (L1363Lo i).toQ ≤ (L1363Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1363Hhi : ∀ i, ((L1363Cq i).toQ : ℝ) ≤ ((L1363Hi i).toQ : ℝ) := by
  intro i
  have h : (L1363Cq i).toQ ≤ (L1363Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1363Hwlo : ∀ i, ((L1363Cq i).toQ : ℝ) - ((L1363Lo i).toQ : ℝ) ≤ ((L1363Wq i).toQ : ℝ) := by
  intro i
  have h : (L1363Cq i).toQ - (L1363Lo i).toQ ≤ (L1363Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1363Hwhi : ∀ i, ((L1363Hi i).toQ : ℝ) - ((L1363Cq i).toQ : ℝ) ≤ ((L1363Wq i).toQ : ℝ) := by
  intro i
  have h : (L1363Hi i).toQ - (L1363Cq i).toQ ≤ (L1363Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1363Ctx : NLCtx L1363Cert :=
  mkCtx L1363Cert L1363Hlo L1363Hhi L1363Hwlo L1363Hwhi

/-- **The packed terminal accepts `L1363`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1363Term : pCheckTerm L1363W L1363Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1363TermPos : ∀ x ∈ L1363Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1363Ctx) L1363W_le L1363W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1363Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1363Shape pshapes_len)
    L1363Shape hpos hfoldPS L1363Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1363Bank {x : Fin 6 → ℝ} (hx : x ∈ L1363Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1363TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1364 -/

def L1364Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1364Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1364Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1364Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1364Cert : NLICert6 := mkRad2Cert L1364Lo L1364Hi L1364Cq L1364Wq

def L1364W : Fin 6 → PInt := rad2W L1364Cert

theorem L1364W_le : ∀ i, (L1364Cert.wq i).toQ ≤ (L1364W i).toQ := rad2W_le _

theorem L1364W_nonneg : ∀ i, 0 ≤ (L1364Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1364Wq i).toQ := by fin_cases i <;> norm_num [L1364Wq, QR.toQ]
  exact h

theorem L1364Shape : L1364Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1364Hlo : ∀ i, ((L1364Lo i).toQ : ℝ) ≤ ((L1364Cq i).toQ : ℝ) := by
  intro i
  have h : (L1364Lo i).toQ ≤ (L1364Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1364Hhi : ∀ i, ((L1364Cq i).toQ : ℝ) ≤ ((L1364Hi i).toQ : ℝ) := by
  intro i
  have h : (L1364Cq i).toQ ≤ (L1364Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1364Hwlo : ∀ i, ((L1364Cq i).toQ : ℝ) - ((L1364Lo i).toQ : ℝ) ≤ ((L1364Wq i).toQ : ℝ) := by
  intro i
  have h : (L1364Cq i).toQ - (L1364Lo i).toQ ≤ (L1364Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1364Hwhi : ∀ i, ((L1364Hi i).toQ : ℝ) - ((L1364Cq i).toQ : ℝ) ≤ ((L1364Wq i).toQ : ℝ) := by
  intro i
  have h : (L1364Hi i).toQ - (L1364Cq i).toQ ≤ (L1364Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1364Ctx : NLCtx L1364Cert :=
  mkCtx L1364Cert L1364Hlo L1364Hhi L1364Hwlo L1364Hwhi

/-- **The packed terminal accepts `L1364`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1364Term : pCheckTerm L1364W L1364Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1364TermPos : ∀ x ∈ L1364Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1364Ctx) L1364W_le L1364W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1364Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1364Shape pshapes_len)
    L1364Shape hpos hfoldPS L1364Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1364Bank {x : Fin 6 → ℝ} (hx : x ∈ L1364Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1364TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1365 -/

def L1365Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1365Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L1365Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(426073 : Int), 199999⟩]
def L1365Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1365Cert : NLICert6 := mkRad2Cert L1365Lo L1365Hi L1365Cq L1365Wq

def L1365W : Fin 6 → PInt := rad2W L1365Cert

theorem L1365W_le : ∀ i, (L1365Cert.wq i).toQ ≤ (L1365W i).toQ := rad2W_le _

theorem L1365W_nonneg : ∀ i, 0 ≤ (L1365Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1365Wq i).toQ := by fin_cases i <;> norm_num [L1365Wq, QR.toQ]
  exact h

theorem L1365Shape : L1365Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1365Hlo : ∀ i, ((L1365Lo i).toQ : ℝ) ≤ ((L1365Cq i).toQ : ℝ) := by
  intro i
  have h : (L1365Lo i).toQ ≤ (L1365Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1365Hhi : ∀ i, ((L1365Cq i).toQ : ℝ) ≤ ((L1365Hi i).toQ : ℝ) := by
  intro i
  have h : (L1365Cq i).toQ ≤ (L1365Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1365Hwlo : ∀ i, ((L1365Cq i).toQ : ℝ) - ((L1365Lo i).toQ : ℝ) ≤ ((L1365Wq i).toQ : ℝ) := by
  intro i
  have h : (L1365Cq i).toQ - (L1365Lo i).toQ ≤ (L1365Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1365Hwhi : ∀ i, ((L1365Hi i).toQ : ℝ) - ((L1365Cq i).toQ : ℝ) ≤ ((L1365Wq i).toQ : ℝ) := by
  intro i
  have h : (L1365Hi i).toQ - (L1365Cq i).toQ ≤ (L1365Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1365Ctx : NLCtx L1365Cert :=
  mkCtx L1365Cert L1365Hlo L1365Hhi L1365Hwlo L1365Hwhi

/-- **The packed terminal accepts `L1365`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1365Term : pCheckTerm L1365W L1365Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1365TermPos : ∀ x ∈ L1365Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1365Ctx) L1365W_le L1365W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1365Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1365Shape pshapes_len)
    L1365Shape hpos hfoldPS L1365Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1365Bank {x : Fin 6 → ℝ} (hx : x ∈ L1365Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1365TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1366 -/

def L1366Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(42897 : Int), 19999⟩]
def L1366Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1366Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(431867 : Int), 199999⟩]
def L1366Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1366Cert : NLICert6 := mkRad2Cert L1366Lo L1366Hi L1366Cq L1366Wq

def L1366W : Fin 6 → PInt := rad2W L1366Cert

theorem L1366W_le : ∀ i, (L1366Cert.wq i).toQ ≤ (L1366W i).toQ := rad2W_le _

theorem L1366W_nonneg : ∀ i, 0 ≤ (L1366Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1366Wq i).toQ := by fin_cases i <;> norm_num [L1366Wq, QR.toQ]
  exact h

theorem L1366Shape : L1366Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1366Hlo : ∀ i, ((L1366Lo i).toQ : ℝ) ≤ ((L1366Cq i).toQ : ℝ) := by
  intro i
  have h : (L1366Lo i).toQ ≤ (L1366Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1366Hhi : ∀ i, ((L1366Cq i).toQ : ℝ) ≤ ((L1366Hi i).toQ : ℝ) := by
  intro i
  have h : (L1366Cq i).toQ ≤ (L1366Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1366Hwlo : ∀ i, ((L1366Cq i).toQ : ℝ) - ((L1366Lo i).toQ : ℝ) ≤ ((L1366Wq i).toQ : ℝ) := by
  intro i
  have h : (L1366Cq i).toQ - (L1366Lo i).toQ ≤ (L1366Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1366Hwhi : ∀ i, ((L1366Hi i).toQ : ℝ) - ((L1366Cq i).toQ : ℝ) ≤ ((L1366Wq i).toQ : ℝ) := by
  intro i
  have h : (L1366Hi i).toQ - (L1366Cq i).toQ ≤ (L1366Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1366Ctx : NLCtx L1366Cert :=
  mkCtx L1366Cert L1366Hlo L1366Hhi L1366Hwlo L1366Hwhi

/-- **The packed terminal accepts `L1366`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1366Term : pCheckTerm L1366W L1366Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1366TermPos : ∀ x ∈ L1366Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1366Ctx) L1366W_le L1366W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1366Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1366Shape pshapes_len)
    L1366Shape hpos hfoldPS L1366Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1366Bank {x : Fin 6 → ℝ} (hx : x ∈ L1366Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1366TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1367 -/

def L1367Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1367Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1367Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1367Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1367Cert : NLICert6 := mkRad2Cert L1367Lo L1367Hi L1367Cq L1367Wq

def L1367W : Fin 6 → PInt := rad2W L1367Cert

theorem L1367W_le : ∀ i, (L1367Cert.wq i).toQ ≤ (L1367W i).toQ := rad2W_le _

theorem L1367W_nonneg : ∀ i, 0 ≤ (L1367Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1367Wq i).toQ := by fin_cases i <;> norm_num [L1367Wq, QR.toQ]
  exact h

theorem L1367Shape : L1367Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1367Hlo : ∀ i, ((L1367Lo i).toQ : ℝ) ≤ ((L1367Cq i).toQ : ℝ) := by
  intro i
  have h : (L1367Lo i).toQ ≤ (L1367Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1367Hhi : ∀ i, ((L1367Cq i).toQ : ℝ) ≤ ((L1367Hi i).toQ : ℝ) := by
  intro i
  have h : (L1367Cq i).toQ ≤ (L1367Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1367Hwlo : ∀ i, ((L1367Cq i).toQ : ℝ) - ((L1367Lo i).toQ : ℝ) ≤ ((L1367Wq i).toQ : ℝ) := by
  intro i
  have h : (L1367Cq i).toQ - (L1367Lo i).toQ ≤ (L1367Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1367Hwhi : ∀ i, ((L1367Hi i).toQ : ℝ) - ((L1367Cq i).toQ : ℝ) ≤ ((L1367Wq i).toQ : ℝ) := by
  intro i
  have h : (L1367Hi i).toQ - (L1367Cq i).toQ ≤ (L1367Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1367Ctx : NLCtx L1367Cert :=
  mkCtx L1367Cert L1367Hlo L1367Hhi L1367Hwlo L1367Hwhi

/-- **The packed terminal accepts `L1367`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1367Term : pCheckTerm L1367W L1367Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1367TermPos : ∀ x ∈ L1367Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1367Ctx) L1367W_le L1367W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1367Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1367Shape pshapes_len)
    L1367Shape hpos hfoldPS L1367Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1367Bank {x : Fin 6 → ℝ} (hx : x ∈ L1367Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1367TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1368 -/

def L1368Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1368Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1368Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1368Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1368Cert : NLICert6 := mkRad2Cert L1368Lo L1368Hi L1368Cq L1368Wq

def L1368W : Fin 6 → PInt := rad2W L1368Cert

theorem L1368W_le : ∀ i, (L1368Cert.wq i).toQ ≤ (L1368W i).toQ := rad2W_le _

theorem L1368W_nonneg : ∀ i, 0 ≤ (L1368Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1368Wq i).toQ := by fin_cases i <;> norm_num [L1368Wq, QR.toQ]
  exact h

theorem L1368Shape : L1368Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1368Hlo : ∀ i, ((L1368Lo i).toQ : ℝ) ≤ ((L1368Cq i).toQ : ℝ) := by
  intro i
  have h : (L1368Lo i).toQ ≤ (L1368Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1368Hhi : ∀ i, ((L1368Cq i).toQ : ℝ) ≤ ((L1368Hi i).toQ : ℝ) := by
  intro i
  have h : (L1368Cq i).toQ ≤ (L1368Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1368Hwlo : ∀ i, ((L1368Cq i).toQ : ℝ) - ((L1368Lo i).toQ : ℝ) ≤ ((L1368Wq i).toQ : ℝ) := by
  intro i
  have h : (L1368Cq i).toQ - (L1368Lo i).toQ ≤ (L1368Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1368Hwhi : ∀ i, ((L1368Hi i).toQ : ℝ) - ((L1368Cq i).toQ : ℝ) ≤ ((L1368Wq i).toQ : ℝ) := by
  intro i
  have h : (L1368Hi i).toQ - (L1368Cq i).toQ ≤ (L1368Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1368Ctx : NLCtx L1368Cert :=
  mkCtx L1368Cert L1368Hlo L1368Hhi L1368Hwlo L1368Hwhi

/-- **The packed terminal accepts `L1368`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1368Term : pCheckTerm L1368W L1368Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1368TermPos : ∀ x ∈ L1368Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1368Ctx) L1368W_le L1368W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1368Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1368Shape pshapes_len)
    L1368Shape hpos hfoldPS L1368Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1368Bank {x : Fin 6 → ℝ} (hx : x ∈ L1368Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1368TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1369 -/

def L1369Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1369Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1369Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1369Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1369Cert : NLICert6 := mkRad2Cert L1369Lo L1369Hi L1369Cq L1369Wq

def L1369W : Fin 6 → PInt := rad2W L1369Cert

theorem L1369W_le : ∀ i, (L1369Cert.wq i).toQ ≤ (L1369W i).toQ := rad2W_le _

theorem L1369W_nonneg : ∀ i, 0 ≤ (L1369Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1369Wq i).toQ := by fin_cases i <;> norm_num [L1369Wq, QR.toQ]
  exact h

theorem L1369Shape : L1369Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1369Hlo : ∀ i, ((L1369Lo i).toQ : ℝ) ≤ ((L1369Cq i).toQ : ℝ) := by
  intro i
  have h : (L1369Lo i).toQ ≤ (L1369Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1369Hhi : ∀ i, ((L1369Cq i).toQ : ℝ) ≤ ((L1369Hi i).toQ : ℝ) := by
  intro i
  have h : (L1369Cq i).toQ ≤ (L1369Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1369Hwlo : ∀ i, ((L1369Cq i).toQ : ℝ) - ((L1369Lo i).toQ : ℝ) ≤ ((L1369Wq i).toQ : ℝ) := by
  intro i
  have h : (L1369Cq i).toQ - (L1369Lo i).toQ ≤ (L1369Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1369Hwhi : ∀ i, ((L1369Hi i).toQ : ℝ) - ((L1369Cq i).toQ : ℝ) ≤ ((L1369Wq i).toQ : ℝ) := by
  intro i
  have h : (L1369Hi i).toQ - (L1369Cq i).toQ ≤ (L1369Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1369Ctx : NLCtx L1369Cert :=
  mkCtx L1369Cert L1369Hlo L1369Hhi L1369Hwlo L1369Hwhi

/-- **The packed terminal accepts `L1369`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1369Term : pCheckTerm L1369W L1369Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1369TermPos : ∀ x ∈ L1369Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1369Ctx) L1369W_le L1369W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1369Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1369Shape pshapes_len)
    L1369Shape hpos hfoldPS L1369Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1369Bank {x : Fin 6 → ℝ} (hx : x ∈ L1369Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1369TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1370 -/

def L1370Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1370Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1370Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1370Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1370Cert : NLICert6 := mkRad2Cert L1370Lo L1370Hi L1370Cq L1370Wq

def L1370W : Fin 6 → PInt := rad2W L1370Cert

theorem L1370W_le : ∀ i, (L1370Cert.wq i).toQ ≤ (L1370W i).toQ := rad2W_le _

theorem L1370W_nonneg : ∀ i, 0 ≤ (L1370Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1370Wq i).toQ := by fin_cases i <;> norm_num [L1370Wq, QR.toQ]
  exact h

theorem L1370Shape : L1370Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1370Hlo : ∀ i, ((L1370Lo i).toQ : ℝ) ≤ ((L1370Cq i).toQ : ℝ) := by
  intro i
  have h : (L1370Lo i).toQ ≤ (L1370Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1370Hhi : ∀ i, ((L1370Cq i).toQ : ℝ) ≤ ((L1370Hi i).toQ : ℝ) := by
  intro i
  have h : (L1370Cq i).toQ ≤ (L1370Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1370Hwlo : ∀ i, ((L1370Cq i).toQ : ℝ) - ((L1370Lo i).toQ : ℝ) ≤ ((L1370Wq i).toQ : ℝ) := by
  intro i
  have h : (L1370Cq i).toQ - (L1370Lo i).toQ ≤ (L1370Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1370Hwhi : ∀ i, ((L1370Hi i).toQ : ℝ) - ((L1370Cq i).toQ : ℝ) ≤ ((L1370Wq i).toQ : ℝ) := by
  intro i
  have h : (L1370Hi i).toQ - (L1370Cq i).toQ ≤ (L1370Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1370Ctx : NLCtx L1370Cert :=
  mkCtx L1370Cert L1370Hlo L1370Hhi L1370Hwlo L1370Hwhi

/-- **The packed terminal accepts `L1370`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1370Term : pCheckTerm L1370W L1370Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1370TermPos : ∀ x ∈ L1370Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1370Ctx) L1370W_le L1370W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1370Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1370Shape pshapes_len)
    L1370Shape hpos hfoldPS L1370Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1370Bank {x : Fin 6 → ℝ} (hx : x ∈ L1370Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1370TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1371 -/

def L1371Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1371Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1371Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1371Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1371Cert : NLICert6 := mkRad2Cert L1371Lo L1371Hi L1371Cq L1371Wq

def L1371W : Fin 6 → PInt := rad2W L1371Cert

theorem L1371W_le : ∀ i, (L1371Cert.wq i).toQ ≤ (L1371W i).toQ := rad2W_le _

theorem L1371W_nonneg : ∀ i, 0 ≤ (L1371Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1371Wq i).toQ := by fin_cases i <;> norm_num [L1371Wq, QR.toQ]
  exact h

theorem L1371Shape : L1371Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1371Hlo : ∀ i, ((L1371Lo i).toQ : ℝ) ≤ ((L1371Cq i).toQ : ℝ) := by
  intro i
  have h : (L1371Lo i).toQ ≤ (L1371Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1371Hhi : ∀ i, ((L1371Cq i).toQ : ℝ) ≤ ((L1371Hi i).toQ : ℝ) := by
  intro i
  have h : (L1371Cq i).toQ ≤ (L1371Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1371Hwlo : ∀ i, ((L1371Cq i).toQ : ℝ) - ((L1371Lo i).toQ : ℝ) ≤ ((L1371Wq i).toQ : ℝ) := by
  intro i
  have h : (L1371Cq i).toQ - (L1371Lo i).toQ ≤ (L1371Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1371Hwhi : ∀ i, ((L1371Hi i).toQ : ℝ) - ((L1371Cq i).toQ : ℝ) ≤ ((L1371Wq i).toQ : ℝ) := by
  intro i
  have h : (L1371Hi i).toQ - (L1371Cq i).toQ ≤ (L1371Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1371Ctx : NLCtx L1371Cert :=
  mkCtx L1371Cert L1371Hlo L1371Hhi L1371Hwlo L1371Hwhi

/-- **The packed terminal accepts `L1371`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1371Term : pCheckTerm L1371W L1371Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1371TermPos : ∀ x ∈ L1371Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1371Ctx) L1371W_le L1371W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1371Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1371Shape pshapes_len)
    L1371Shape hpos hfoldPS L1371Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1371Bank {x : Fin 6 → ℝ} (hx : x ∈ L1371Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1371TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1372 -/

def L1372Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1372Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1372Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1372Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1372Cert : NLICert6 := mkRad2Cert L1372Lo L1372Hi L1372Cq L1372Wq

def L1372W : Fin 6 → PInt := rad2W L1372Cert

theorem L1372W_le : ∀ i, (L1372Cert.wq i).toQ ≤ (L1372W i).toQ := rad2W_le _

theorem L1372W_nonneg : ∀ i, 0 ≤ (L1372Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1372Wq i).toQ := by fin_cases i <;> norm_num [L1372Wq, QR.toQ]
  exact h

theorem L1372Shape : L1372Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1372Hlo : ∀ i, ((L1372Lo i).toQ : ℝ) ≤ ((L1372Cq i).toQ : ℝ) := by
  intro i
  have h : (L1372Lo i).toQ ≤ (L1372Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1372Hhi : ∀ i, ((L1372Cq i).toQ : ℝ) ≤ ((L1372Hi i).toQ : ℝ) := by
  intro i
  have h : (L1372Cq i).toQ ≤ (L1372Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1372Hwlo : ∀ i, ((L1372Cq i).toQ : ℝ) - ((L1372Lo i).toQ : ℝ) ≤ ((L1372Wq i).toQ : ℝ) := by
  intro i
  have h : (L1372Cq i).toQ - (L1372Lo i).toQ ≤ (L1372Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1372Hwhi : ∀ i, ((L1372Hi i).toQ : ℝ) - ((L1372Cq i).toQ : ℝ) ≤ ((L1372Wq i).toQ : ℝ) := by
  intro i
  have h : (L1372Hi i).toQ - (L1372Cq i).toQ ≤ (L1372Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1372Ctx : NLCtx L1372Cert :=
  mkCtx L1372Cert L1372Hlo L1372Hhi L1372Hwlo L1372Hwhi

/-- **The packed terminal accepts `L1372`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1372Term : pCheckTerm L1372W L1372Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1372TermPos : ∀ x ∈ L1372Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1372Ctx) L1372W_le L1372W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1372Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1372Shape pshapes_len)
    L1372Shape hpos hfoldPS L1372Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1372Bank {x : Fin 6 → ℝ} (hx : x ∈ L1372Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1372TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1373 -/

def L1373Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1373Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1373Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1373Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1373Cert : NLICert6 := mkRad2Cert L1373Lo L1373Hi L1373Cq L1373Wq

def L1373W : Fin 6 → PInt := rad2W L1373Cert

theorem L1373W_le : ∀ i, (L1373Cert.wq i).toQ ≤ (L1373W i).toQ := rad2W_le _

theorem L1373W_nonneg : ∀ i, 0 ≤ (L1373Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1373Wq i).toQ := by fin_cases i <;> norm_num [L1373Wq, QR.toQ]
  exact h

theorem L1373Shape : L1373Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1373Hlo : ∀ i, ((L1373Lo i).toQ : ℝ) ≤ ((L1373Cq i).toQ : ℝ) := by
  intro i
  have h : (L1373Lo i).toQ ≤ (L1373Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1373Hhi : ∀ i, ((L1373Cq i).toQ : ℝ) ≤ ((L1373Hi i).toQ : ℝ) := by
  intro i
  have h : (L1373Cq i).toQ ≤ (L1373Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1373Hwlo : ∀ i, ((L1373Cq i).toQ : ℝ) - ((L1373Lo i).toQ : ℝ) ≤ ((L1373Wq i).toQ : ℝ) := by
  intro i
  have h : (L1373Cq i).toQ - (L1373Lo i).toQ ≤ (L1373Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1373Hwhi : ∀ i, ((L1373Hi i).toQ : ℝ) - ((L1373Cq i).toQ : ℝ) ≤ ((L1373Wq i).toQ : ℝ) := by
  intro i
  have h : (L1373Hi i).toQ - (L1373Cq i).toQ ≤ (L1373Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1373Ctx : NLCtx L1373Cert :=
  mkCtx L1373Cert L1373Hlo L1373Hhi L1373Hwlo L1373Hwhi

/-- **The packed terminal accepts `L1373`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1373Term : pCheckTerm L1373W L1373Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1373TermPos : ∀ x ∈ L1373Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1373Ctx) L1373W_le L1373W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1373Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1373Shape pshapes_len)
    L1373Shape hpos hfoldPS L1373Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1373Bank {x : Fin 6 → ℝ} (hx : x ∈ L1373Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1373TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1374 -/

def L1374Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1374Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1374Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1374Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1374Cert : NLICert6 := mkRad2Cert L1374Lo L1374Hi L1374Cq L1374Wq

def L1374W : Fin 6 → PInt := rad2W L1374Cert

theorem L1374W_le : ∀ i, (L1374Cert.wq i).toQ ≤ (L1374W i).toQ := rad2W_le _

theorem L1374W_nonneg : ∀ i, 0 ≤ (L1374Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1374Wq i).toQ := by fin_cases i <;> norm_num [L1374Wq, QR.toQ]
  exact h

theorem L1374Shape : L1374Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1374Hlo : ∀ i, ((L1374Lo i).toQ : ℝ) ≤ ((L1374Cq i).toQ : ℝ) := by
  intro i
  have h : (L1374Lo i).toQ ≤ (L1374Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1374Hhi : ∀ i, ((L1374Cq i).toQ : ℝ) ≤ ((L1374Hi i).toQ : ℝ) := by
  intro i
  have h : (L1374Cq i).toQ ≤ (L1374Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1374Hwlo : ∀ i, ((L1374Cq i).toQ : ℝ) - ((L1374Lo i).toQ : ℝ) ≤ ((L1374Wq i).toQ : ℝ) := by
  intro i
  have h : (L1374Cq i).toQ - (L1374Lo i).toQ ≤ (L1374Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1374Hwhi : ∀ i, ((L1374Hi i).toQ : ℝ) - ((L1374Cq i).toQ : ℝ) ≤ ((L1374Wq i).toQ : ℝ) := by
  intro i
  have h : (L1374Hi i).toQ - (L1374Cq i).toQ ≤ (L1374Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1374Ctx : NLCtx L1374Cert :=
  mkCtx L1374Cert L1374Hlo L1374Hhi L1374Hwlo L1374Hwhi

/-- **The packed terminal accepts `L1374`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1374Term : pCheckTerm L1374W L1374Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1374TermPos : ∀ x ∈ L1374Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1374Ctx) L1374W_le L1374W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1374Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1374Shape pshapes_len)
    L1374Shape hpos hfoldPS L1374Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1374Bank {x : Fin 6 → ℝ} (hx : x ∈ L1374Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1374TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1375 -/

def L1375Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1375Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1375Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1375Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1375Cert : NLICert6 := mkRad2Cert L1375Lo L1375Hi L1375Cq L1375Wq

def L1375W : Fin 6 → PInt := rad2W L1375Cert

theorem L1375W_le : ∀ i, (L1375Cert.wq i).toQ ≤ (L1375W i).toQ := rad2W_le _

theorem L1375W_nonneg : ∀ i, 0 ≤ (L1375Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1375Wq i).toQ := by fin_cases i <;> norm_num [L1375Wq, QR.toQ]
  exact h

theorem L1375Shape : L1375Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1375Hlo : ∀ i, ((L1375Lo i).toQ : ℝ) ≤ ((L1375Cq i).toQ : ℝ) := by
  intro i
  have h : (L1375Lo i).toQ ≤ (L1375Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1375Hhi : ∀ i, ((L1375Cq i).toQ : ℝ) ≤ ((L1375Hi i).toQ : ℝ) := by
  intro i
  have h : (L1375Cq i).toQ ≤ (L1375Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1375Hwlo : ∀ i, ((L1375Cq i).toQ : ℝ) - ((L1375Lo i).toQ : ℝ) ≤ ((L1375Wq i).toQ : ℝ) := by
  intro i
  have h : (L1375Cq i).toQ - (L1375Lo i).toQ ≤ (L1375Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1375Hwhi : ∀ i, ((L1375Hi i).toQ : ℝ) - ((L1375Cq i).toQ : ℝ) ≤ ((L1375Wq i).toQ : ℝ) := by
  intro i
  have h : (L1375Hi i).toQ - (L1375Cq i).toQ ≤ (L1375Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1375Ctx : NLCtx L1375Cert :=
  mkCtx L1375Cert L1375Hlo L1375Hhi L1375Hwlo L1375Hwhi

/-- **The packed terminal accepts `L1375`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1375Term : pCheckTerm L1375W L1375Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1375TermPos : ∀ x ∈ L1375Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1375Ctx) L1375W_le L1375W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1375Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1375Shape pshapes_len)
    L1375Shape hpos hfoldPS L1375Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1375Bank {x : Fin 6 → ℝ} (hx : x ∈ L1375Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1375TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
