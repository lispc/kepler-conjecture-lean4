/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_110 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1760 -/

def L1760Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1760Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1760Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1760Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1760Cert : NLICert6 := mkRad2Cert L1760Lo L1760Hi L1760Cq L1760Wq

def L1760W : Fin 6 → PInt := rad2W L1760Cert

theorem L1760W_le : ∀ i, (L1760Cert.wq i).toQ ≤ (L1760W i).toQ := rad2W_le _

theorem L1760W_nonneg : ∀ i, 0 ≤ (L1760Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1760Wq i).toQ := by fin_cases i <;> norm_num [L1760Wq, QR.toQ]
  exact h

theorem L1760Shape : L1760Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1760Hlo : ∀ i, ((L1760Lo i).toQ : ℝ) ≤ ((L1760Cq i).toQ : ℝ) := by
  intro i
  have h : (L1760Lo i).toQ ≤ (L1760Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1760Hhi : ∀ i, ((L1760Cq i).toQ : ℝ) ≤ ((L1760Hi i).toQ : ℝ) := by
  intro i
  have h : (L1760Cq i).toQ ≤ (L1760Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1760Hwlo : ∀ i, ((L1760Cq i).toQ : ℝ) - ((L1760Lo i).toQ : ℝ) ≤ ((L1760Wq i).toQ : ℝ) := by
  intro i
  have h : (L1760Cq i).toQ - (L1760Lo i).toQ ≤ (L1760Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1760Hwhi : ∀ i, ((L1760Hi i).toQ : ℝ) - ((L1760Cq i).toQ : ℝ) ≤ ((L1760Wq i).toQ : ℝ) := by
  intro i
  have h : (L1760Hi i).toQ - (L1760Cq i).toQ ≤ (L1760Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1760Ctx : NLCtx L1760Cert :=
  mkCtx L1760Cert L1760Hlo L1760Hhi L1760Hwlo L1760Hwhi

/-- **The packed terminal accepts `L1760`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1760Term : pCheckTerm L1760W L1760Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1760TermPos : ∀ x ∈ L1760Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1760Ctx) L1760W_le L1760W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1760Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1760Shape pshapes_len)
    L1760Shape hpos hfoldPS L1760Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1760Bank {x : Fin 6 → ℝ} (hx : x ∈ L1760Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1760TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1761 -/

def L1761Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1761Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1761Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1761Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1761Cert : NLICert6 := mkRad2Cert L1761Lo L1761Hi L1761Cq L1761Wq

def L1761W : Fin 6 → PInt := rad2W L1761Cert

theorem L1761W_le : ∀ i, (L1761Cert.wq i).toQ ≤ (L1761W i).toQ := rad2W_le _

theorem L1761W_nonneg : ∀ i, 0 ≤ (L1761Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1761Wq i).toQ := by fin_cases i <;> norm_num [L1761Wq, QR.toQ]
  exact h

theorem L1761Shape : L1761Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1761Hlo : ∀ i, ((L1761Lo i).toQ : ℝ) ≤ ((L1761Cq i).toQ : ℝ) := by
  intro i
  have h : (L1761Lo i).toQ ≤ (L1761Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1761Hhi : ∀ i, ((L1761Cq i).toQ : ℝ) ≤ ((L1761Hi i).toQ : ℝ) := by
  intro i
  have h : (L1761Cq i).toQ ≤ (L1761Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1761Hwlo : ∀ i, ((L1761Cq i).toQ : ℝ) - ((L1761Lo i).toQ : ℝ) ≤ ((L1761Wq i).toQ : ℝ) := by
  intro i
  have h : (L1761Cq i).toQ - (L1761Lo i).toQ ≤ (L1761Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1761Hwhi : ∀ i, ((L1761Hi i).toQ : ℝ) - ((L1761Cq i).toQ : ℝ) ≤ ((L1761Wq i).toQ : ℝ) := by
  intro i
  have h : (L1761Hi i).toQ - (L1761Cq i).toQ ≤ (L1761Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1761Ctx : NLCtx L1761Cert :=
  mkCtx L1761Cert L1761Hlo L1761Hhi L1761Hwlo L1761Hwhi

/-- **The packed terminal accepts `L1761`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1761Term : pCheckTerm L1761W L1761Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1761TermPos : ∀ x ∈ L1761Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1761Ctx) L1761W_le L1761W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1761Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1761Shape pshapes_len)
    L1761Shape hpos hfoldPS L1761Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1761Bank {x : Fin 6 → ℝ} (hx : x ∈ L1761Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1761TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1762 -/

def L1762Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1762Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1762Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1762Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1762Cert : NLICert6 := mkRad2Cert L1762Lo L1762Hi L1762Cq L1762Wq

def L1762W : Fin 6 → PInt := rad2W L1762Cert

theorem L1762W_le : ∀ i, (L1762Cert.wq i).toQ ≤ (L1762W i).toQ := rad2W_le _

theorem L1762W_nonneg : ∀ i, 0 ≤ (L1762Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1762Wq i).toQ := by fin_cases i <;> norm_num [L1762Wq, QR.toQ]
  exact h

theorem L1762Shape : L1762Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1762Hlo : ∀ i, ((L1762Lo i).toQ : ℝ) ≤ ((L1762Cq i).toQ : ℝ) := by
  intro i
  have h : (L1762Lo i).toQ ≤ (L1762Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1762Hhi : ∀ i, ((L1762Cq i).toQ : ℝ) ≤ ((L1762Hi i).toQ : ℝ) := by
  intro i
  have h : (L1762Cq i).toQ ≤ (L1762Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1762Hwlo : ∀ i, ((L1762Cq i).toQ : ℝ) - ((L1762Lo i).toQ : ℝ) ≤ ((L1762Wq i).toQ : ℝ) := by
  intro i
  have h : (L1762Cq i).toQ - (L1762Lo i).toQ ≤ (L1762Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1762Hwhi : ∀ i, ((L1762Hi i).toQ : ℝ) - ((L1762Cq i).toQ : ℝ) ≤ ((L1762Wq i).toQ : ℝ) := by
  intro i
  have h : (L1762Hi i).toQ - (L1762Cq i).toQ ≤ (L1762Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1762Ctx : NLCtx L1762Cert :=
  mkCtx L1762Cert L1762Hlo L1762Hhi L1762Hwlo L1762Hwhi

/-- **The packed terminal accepts `L1762`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1762Term : pCheckTerm L1762W L1762Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1762TermPos : ∀ x ∈ L1762Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1762Ctx) L1762W_le L1762W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1762Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1762Shape pshapes_len)
    L1762Shape hpos hfoldPS L1762Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1762Bank {x : Fin 6 → ℝ} (hx : x ∈ L1762Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1762TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1763 -/

def L1763Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1763Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1763Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1763Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1763Cert : NLICert6 := mkRad2Cert L1763Lo L1763Hi L1763Cq L1763Wq

def L1763W : Fin 6 → PInt := rad2W L1763Cert

theorem L1763W_le : ∀ i, (L1763Cert.wq i).toQ ≤ (L1763W i).toQ := rad2W_le _

theorem L1763W_nonneg : ∀ i, 0 ≤ (L1763Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1763Wq i).toQ := by fin_cases i <;> norm_num [L1763Wq, QR.toQ]
  exact h

theorem L1763Shape : L1763Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1763Hlo : ∀ i, ((L1763Lo i).toQ : ℝ) ≤ ((L1763Cq i).toQ : ℝ) := by
  intro i
  have h : (L1763Lo i).toQ ≤ (L1763Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1763Hhi : ∀ i, ((L1763Cq i).toQ : ℝ) ≤ ((L1763Hi i).toQ : ℝ) := by
  intro i
  have h : (L1763Cq i).toQ ≤ (L1763Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1763Hwlo : ∀ i, ((L1763Cq i).toQ : ℝ) - ((L1763Lo i).toQ : ℝ) ≤ ((L1763Wq i).toQ : ℝ) := by
  intro i
  have h : (L1763Cq i).toQ - (L1763Lo i).toQ ≤ (L1763Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1763Hwhi : ∀ i, ((L1763Hi i).toQ : ℝ) - ((L1763Cq i).toQ : ℝ) ≤ ((L1763Wq i).toQ : ℝ) := by
  intro i
  have h : (L1763Hi i).toQ - (L1763Cq i).toQ ≤ (L1763Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1763Ctx : NLCtx L1763Cert :=
  mkCtx L1763Cert L1763Hlo L1763Hhi L1763Hwlo L1763Hwhi

/-- **The packed terminal accepts `L1763`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1763Term : pCheckTerm L1763W L1763Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1763TermPos : ∀ x ∈ L1763Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1763Ctx) L1763W_le L1763W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1763Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1763Shape pshapes_len)
    L1763Shape hpos hfoldPS L1763Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1763Bank {x : Fin 6 → ℝ} (hx : x ∈ L1763Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1763TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1764 -/

def L1764Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1764Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1764Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1764Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1764Cert : NLICert6 := mkRad2Cert L1764Lo L1764Hi L1764Cq L1764Wq

def L1764W : Fin 6 → PInt := rad2W L1764Cert

theorem L1764W_le : ∀ i, (L1764Cert.wq i).toQ ≤ (L1764W i).toQ := rad2W_le _

theorem L1764W_nonneg : ∀ i, 0 ≤ (L1764Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1764Wq i).toQ := by fin_cases i <;> norm_num [L1764Wq, QR.toQ]
  exact h

theorem L1764Shape : L1764Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1764Hlo : ∀ i, ((L1764Lo i).toQ : ℝ) ≤ ((L1764Cq i).toQ : ℝ) := by
  intro i
  have h : (L1764Lo i).toQ ≤ (L1764Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1764Hhi : ∀ i, ((L1764Cq i).toQ : ℝ) ≤ ((L1764Hi i).toQ : ℝ) := by
  intro i
  have h : (L1764Cq i).toQ ≤ (L1764Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1764Hwlo : ∀ i, ((L1764Cq i).toQ : ℝ) - ((L1764Lo i).toQ : ℝ) ≤ ((L1764Wq i).toQ : ℝ) := by
  intro i
  have h : (L1764Cq i).toQ - (L1764Lo i).toQ ≤ (L1764Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1764Hwhi : ∀ i, ((L1764Hi i).toQ : ℝ) - ((L1764Cq i).toQ : ℝ) ≤ ((L1764Wq i).toQ : ℝ) := by
  intro i
  have h : (L1764Hi i).toQ - (L1764Cq i).toQ ≤ (L1764Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1764Ctx : NLCtx L1764Cert :=
  mkCtx L1764Cert L1764Hlo L1764Hhi L1764Hwlo L1764Hwhi

/-- **The packed terminal accepts `L1764`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1764Term : pCheckTerm L1764W L1764Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1764TermPos : ∀ x ∈ L1764Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1764Ctx) L1764W_le L1764W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1764Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1764Shape pshapes_len)
    L1764Shape hpos hfoldPS L1764Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1764Bank {x : Fin 6 → ℝ} (hx : x ∈ L1764Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1764TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1765 -/

def L1765Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1765Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1765Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1765Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1765Cert : NLICert6 := mkRad2Cert L1765Lo L1765Hi L1765Cq L1765Wq

def L1765W : Fin 6 → PInt := rad2W L1765Cert

theorem L1765W_le : ∀ i, (L1765Cert.wq i).toQ ≤ (L1765W i).toQ := rad2W_le _

theorem L1765W_nonneg : ∀ i, 0 ≤ (L1765Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1765Wq i).toQ := by fin_cases i <;> norm_num [L1765Wq, QR.toQ]
  exact h

theorem L1765Shape : L1765Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1765Hlo : ∀ i, ((L1765Lo i).toQ : ℝ) ≤ ((L1765Cq i).toQ : ℝ) := by
  intro i
  have h : (L1765Lo i).toQ ≤ (L1765Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1765Hhi : ∀ i, ((L1765Cq i).toQ : ℝ) ≤ ((L1765Hi i).toQ : ℝ) := by
  intro i
  have h : (L1765Cq i).toQ ≤ (L1765Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1765Hwlo : ∀ i, ((L1765Cq i).toQ : ℝ) - ((L1765Lo i).toQ : ℝ) ≤ ((L1765Wq i).toQ : ℝ) := by
  intro i
  have h : (L1765Cq i).toQ - (L1765Lo i).toQ ≤ (L1765Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1765Hwhi : ∀ i, ((L1765Hi i).toQ : ℝ) - ((L1765Cq i).toQ : ℝ) ≤ ((L1765Wq i).toQ : ℝ) := by
  intro i
  have h : (L1765Hi i).toQ - (L1765Cq i).toQ ≤ (L1765Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1765Ctx : NLCtx L1765Cert :=
  mkCtx L1765Cert L1765Hlo L1765Hhi L1765Hwlo L1765Hwhi

/-- **The packed terminal accepts `L1765`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1765Term : pCheckTerm L1765W L1765Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1765TermPos : ∀ x ∈ L1765Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1765Ctx) L1765W_le L1765W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1765Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1765Shape pshapes_len)
    L1765Shape hpos hfoldPS L1765Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1765Bank {x : Fin 6 → ℝ} (hx : x ∈ L1765Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1765TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1766 -/

def L1766Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1766Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1766Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1766Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1766Cert : NLICert6 := mkRad2Cert L1766Lo L1766Hi L1766Cq L1766Wq

def L1766W : Fin 6 → PInt := rad2W L1766Cert

theorem L1766W_le : ∀ i, (L1766Cert.wq i).toQ ≤ (L1766W i).toQ := rad2W_le _

theorem L1766W_nonneg : ∀ i, 0 ≤ (L1766Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1766Wq i).toQ := by fin_cases i <;> norm_num [L1766Wq, QR.toQ]
  exact h

theorem L1766Shape : L1766Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1766Hlo : ∀ i, ((L1766Lo i).toQ : ℝ) ≤ ((L1766Cq i).toQ : ℝ) := by
  intro i
  have h : (L1766Lo i).toQ ≤ (L1766Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1766Hhi : ∀ i, ((L1766Cq i).toQ : ℝ) ≤ ((L1766Hi i).toQ : ℝ) := by
  intro i
  have h : (L1766Cq i).toQ ≤ (L1766Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1766Hwlo : ∀ i, ((L1766Cq i).toQ : ℝ) - ((L1766Lo i).toQ : ℝ) ≤ ((L1766Wq i).toQ : ℝ) := by
  intro i
  have h : (L1766Cq i).toQ - (L1766Lo i).toQ ≤ (L1766Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1766Hwhi : ∀ i, ((L1766Hi i).toQ : ℝ) - ((L1766Cq i).toQ : ℝ) ≤ ((L1766Wq i).toQ : ℝ) := by
  intro i
  have h : (L1766Hi i).toQ - (L1766Cq i).toQ ≤ (L1766Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1766Ctx : NLCtx L1766Cert :=
  mkCtx L1766Cert L1766Hlo L1766Hhi L1766Hwlo L1766Hwhi

/-- **The packed terminal accepts `L1766`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1766Term : pCheckTerm L1766W L1766Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1766TermPos : ∀ x ∈ L1766Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1766Ctx) L1766W_le L1766W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1766Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1766Shape pshapes_len)
    L1766Shape hpos hfoldPS L1766Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1766Bank {x : Fin 6 → ℝ} (hx : x ∈ L1766Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1766TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1767 -/

def L1767Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1767Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1767Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1767Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1767Cert : NLICert6 := mkRad2Cert L1767Lo L1767Hi L1767Cq L1767Wq

def L1767W : Fin 6 → PInt := rad2W L1767Cert

theorem L1767W_le : ∀ i, (L1767Cert.wq i).toQ ≤ (L1767W i).toQ := rad2W_le _

theorem L1767W_nonneg : ∀ i, 0 ≤ (L1767Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1767Wq i).toQ := by fin_cases i <;> norm_num [L1767Wq, QR.toQ]
  exact h

theorem L1767Shape : L1767Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1767Hlo : ∀ i, ((L1767Lo i).toQ : ℝ) ≤ ((L1767Cq i).toQ : ℝ) := by
  intro i
  have h : (L1767Lo i).toQ ≤ (L1767Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1767Hhi : ∀ i, ((L1767Cq i).toQ : ℝ) ≤ ((L1767Hi i).toQ : ℝ) := by
  intro i
  have h : (L1767Cq i).toQ ≤ (L1767Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1767Hwlo : ∀ i, ((L1767Cq i).toQ : ℝ) - ((L1767Lo i).toQ : ℝ) ≤ ((L1767Wq i).toQ : ℝ) := by
  intro i
  have h : (L1767Cq i).toQ - (L1767Lo i).toQ ≤ (L1767Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1767Hwhi : ∀ i, ((L1767Hi i).toQ : ℝ) - ((L1767Cq i).toQ : ℝ) ≤ ((L1767Wq i).toQ : ℝ) := by
  intro i
  have h : (L1767Hi i).toQ - (L1767Cq i).toQ ≤ (L1767Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1767Ctx : NLCtx L1767Cert :=
  mkCtx L1767Cert L1767Hlo L1767Hhi L1767Hwlo L1767Hwhi

/-- **The packed terminal accepts `L1767`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1767Term : pCheckTerm L1767W L1767Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1767TermPos : ∀ x ∈ L1767Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1767Ctx) L1767W_le L1767W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1767Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1767Shape pshapes_len)
    L1767Shape hpos hfoldPS L1767Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1767Bank {x : Fin 6 → ℝ} (hx : x ∈ L1767Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1767TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1768 -/

def L1768Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1768Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1768Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1768Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1768Cert : NLICert6 := mkRad2Cert L1768Lo L1768Hi L1768Cq L1768Wq

def L1768W : Fin 6 → PInt := rad2W L1768Cert

theorem L1768W_le : ∀ i, (L1768Cert.wq i).toQ ≤ (L1768W i).toQ := rad2W_le _

theorem L1768W_nonneg : ∀ i, 0 ≤ (L1768Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1768Wq i).toQ := by fin_cases i <;> norm_num [L1768Wq, QR.toQ]
  exact h

theorem L1768Shape : L1768Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1768Hlo : ∀ i, ((L1768Lo i).toQ : ℝ) ≤ ((L1768Cq i).toQ : ℝ) := by
  intro i
  have h : (L1768Lo i).toQ ≤ (L1768Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1768Hhi : ∀ i, ((L1768Cq i).toQ : ℝ) ≤ ((L1768Hi i).toQ : ℝ) := by
  intro i
  have h : (L1768Cq i).toQ ≤ (L1768Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1768Hwlo : ∀ i, ((L1768Cq i).toQ : ℝ) - ((L1768Lo i).toQ : ℝ) ≤ ((L1768Wq i).toQ : ℝ) := by
  intro i
  have h : (L1768Cq i).toQ - (L1768Lo i).toQ ≤ (L1768Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1768Hwhi : ∀ i, ((L1768Hi i).toQ : ℝ) - ((L1768Cq i).toQ : ℝ) ≤ ((L1768Wq i).toQ : ℝ) := by
  intro i
  have h : (L1768Hi i).toQ - (L1768Cq i).toQ ≤ (L1768Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1768Ctx : NLCtx L1768Cert :=
  mkCtx L1768Cert L1768Hlo L1768Hhi L1768Hwlo L1768Hwhi

/-- **The packed terminal accepts `L1768`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1768Term : pCheckTerm L1768W L1768Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1768TermPos : ∀ x ∈ L1768Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1768Ctx) L1768W_le L1768W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1768Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1768Shape pshapes_len)
    L1768Shape hpos hfoldPS L1768Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1768Bank {x : Fin 6 → ℝ} (hx : x ∈ L1768Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1768TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1769 -/

def L1769Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1769Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1769Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1769Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1769Cert : NLICert6 := mkRad2Cert L1769Lo L1769Hi L1769Cq L1769Wq

def L1769W : Fin 6 → PInt := rad2W L1769Cert

theorem L1769W_le : ∀ i, (L1769Cert.wq i).toQ ≤ (L1769W i).toQ := rad2W_le _

theorem L1769W_nonneg : ∀ i, 0 ≤ (L1769Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1769Wq i).toQ := by fin_cases i <;> norm_num [L1769Wq, QR.toQ]
  exact h

theorem L1769Shape : L1769Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1769Hlo : ∀ i, ((L1769Lo i).toQ : ℝ) ≤ ((L1769Cq i).toQ : ℝ) := by
  intro i
  have h : (L1769Lo i).toQ ≤ (L1769Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1769Hhi : ∀ i, ((L1769Cq i).toQ : ℝ) ≤ ((L1769Hi i).toQ : ℝ) := by
  intro i
  have h : (L1769Cq i).toQ ≤ (L1769Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1769Hwlo : ∀ i, ((L1769Cq i).toQ : ℝ) - ((L1769Lo i).toQ : ℝ) ≤ ((L1769Wq i).toQ : ℝ) := by
  intro i
  have h : (L1769Cq i).toQ - (L1769Lo i).toQ ≤ (L1769Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1769Hwhi : ∀ i, ((L1769Hi i).toQ : ℝ) - ((L1769Cq i).toQ : ℝ) ≤ ((L1769Wq i).toQ : ℝ) := by
  intro i
  have h : (L1769Hi i).toQ - (L1769Cq i).toQ ≤ (L1769Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1769Ctx : NLCtx L1769Cert :=
  mkCtx L1769Cert L1769Hlo L1769Hhi L1769Hwlo L1769Hwhi

/-- **The packed terminal accepts `L1769`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1769Term : pCheckTerm L1769W L1769Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1769TermPos : ∀ x ∈ L1769Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1769Ctx) L1769W_le L1769W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1769Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1769Shape pshapes_len)
    L1769Shape hpos hfoldPS L1769Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1769Bank {x : Fin 6 → ℝ} (hx : x ∈ L1769Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1769TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1770 -/

def L1770Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1770Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1770Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1770Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1770Cert : NLICert6 := mkRad2Cert L1770Lo L1770Hi L1770Cq L1770Wq

def L1770W : Fin 6 → PInt := rad2W L1770Cert

theorem L1770W_le : ∀ i, (L1770Cert.wq i).toQ ≤ (L1770W i).toQ := rad2W_le _

theorem L1770W_nonneg : ∀ i, 0 ≤ (L1770Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1770Wq i).toQ := by fin_cases i <;> norm_num [L1770Wq, QR.toQ]
  exact h

theorem L1770Shape : L1770Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1770Hlo : ∀ i, ((L1770Lo i).toQ : ℝ) ≤ ((L1770Cq i).toQ : ℝ) := by
  intro i
  have h : (L1770Lo i).toQ ≤ (L1770Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1770Hhi : ∀ i, ((L1770Cq i).toQ : ℝ) ≤ ((L1770Hi i).toQ : ℝ) := by
  intro i
  have h : (L1770Cq i).toQ ≤ (L1770Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1770Hwlo : ∀ i, ((L1770Cq i).toQ : ℝ) - ((L1770Lo i).toQ : ℝ) ≤ ((L1770Wq i).toQ : ℝ) := by
  intro i
  have h : (L1770Cq i).toQ - (L1770Lo i).toQ ≤ (L1770Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1770Hwhi : ∀ i, ((L1770Hi i).toQ : ℝ) - ((L1770Cq i).toQ : ℝ) ≤ ((L1770Wq i).toQ : ℝ) := by
  intro i
  have h : (L1770Hi i).toQ - (L1770Cq i).toQ ≤ (L1770Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1770Ctx : NLCtx L1770Cert :=
  mkCtx L1770Cert L1770Hlo L1770Hhi L1770Hwlo L1770Hwhi

/-- **The packed terminal accepts `L1770`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1770Term : pCheckTerm L1770W L1770Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1770TermPos : ∀ x ∈ L1770Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1770Ctx) L1770W_le L1770W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1770Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1770Shape pshapes_len)
    L1770Shape hpos hfoldPS L1770Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1770Bank {x : Fin 6 → ℝ} (hx : x ∈ L1770Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1770TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1771 -/

def L1771Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1771Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1771Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1771Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1771Cert : NLICert6 := mkRad2Cert L1771Lo L1771Hi L1771Cq L1771Wq

def L1771W : Fin 6 → PInt := rad2W L1771Cert

theorem L1771W_le : ∀ i, (L1771Cert.wq i).toQ ≤ (L1771W i).toQ := rad2W_le _

theorem L1771W_nonneg : ∀ i, 0 ≤ (L1771Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1771Wq i).toQ := by fin_cases i <;> norm_num [L1771Wq, QR.toQ]
  exact h

theorem L1771Shape : L1771Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1771Hlo : ∀ i, ((L1771Lo i).toQ : ℝ) ≤ ((L1771Cq i).toQ : ℝ) := by
  intro i
  have h : (L1771Lo i).toQ ≤ (L1771Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1771Hhi : ∀ i, ((L1771Cq i).toQ : ℝ) ≤ ((L1771Hi i).toQ : ℝ) := by
  intro i
  have h : (L1771Cq i).toQ ≤ (L1771Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1771Hwlo : ∀ i, ((L1771Cq i).toQ : ℝ) - ((L1771Lo i).toQ : ℝ) ≤ ((L1771Wq i).toQ : ℝ) := by
  intro i
  have h : (L1771Cq i).toQ - (L1771Lo i).toQ ≤ (L1771Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1771Hwhi : ∀ i, ((L1771Hi i).toQ : ℝ) - ((L1771Cq i).toQ : ℝ) ≤ ((L1771Wq i).toQ : ℝ) := by
  intro i
  have h : (L1771Hi i).toQ - (L1771Cq i).toQ ≤ (L1771Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1771Ctx : NLCtx L1771Cert :=
  mkCtx L1771Cert L1771Hlo L1771Hhi L1771Hwlo L1771Hwhi

/-- **The packed terminal accepts `L1771`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1771Term : pCheckTerm L1771W L1771Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1771TermPos : ∀ x ∈ L1771Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1771Ctx) L1771W_le L1771W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1771Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1771Shape pshapes_len)
    L1771Shape hpos hfoldPS L1771Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1771Bank {x : Fin 6 → ℝ} (hx : x ∈ L1771Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1771TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1772 -/

def L1772Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1772Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1772Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1772Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1772Cert : NLICert6 := mkRad2Cert L1772Lo L1772Hi L1772Cq L1772Wq

def L1772W : Fin 6 → PInt := rad2W L1772Cert

theorem L1772W_le : ∀ i, (L1772Cert.wq i).toQ ≤ (L1772W i).toQ := rad2W_le _

theorem L1772W_nonneg : ∀ i, 0 ≤ (L1772Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1772Wq i).toQ := by fin_cases i <;> norm_num [L1772Wq, QR.toQ]
  exact h

theorem L1772Shape : L1772Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1772Hlo : ∀ i, ((L1772Lo i).toQ : ℝ) ≤ ((L1772Cq i).toQ : ℝ) := by
  intro i
  have h : (L1772Lo i).toQ ≤ (L1772Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1772Hhi : ∀ i, ((L1772Cq i).toQ : ℝ) ≤ ((L1772Hi i).toQ : ℝ) := by
  intro i
  have h : (L1772Cq i).toQ ≤ (L1772Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1772Hwlo : ∀ i, ((L1772Cq i).toQ : ℝ) - ((L1772Lo i).toQ : ℝ) ≤ ((L1772Wq i).toQ : ℝ) := by
  intro i
  have h : (L1772Cq i).toQ - (L1772Lo i).toQ ≤ (L1772Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1772Hwhi : ∀ i, ((L1772Hi i).toQ : ℝ) - ((L1772Cq i).toQ : ℝ) ≤ ((L1772Wq i).toQ : ℝ) := by
  intro i
  have h : (L1772Hi i).toQ - (L1772Cq i).toQ ≤ (L1772Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1772Ctx : NLCtx L1772Cert :=
  mkCtx L1772Cert L1772Hlo L1772Hhi L1772Hwlo L1772Hwhi

/-- **The packed terminal accepts `L1772`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1772Term : pCheckTerm L1772W L1772Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1772TermPos : ∀ x ∈ L1772Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1772Ctx) L1772W_le L1772W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1772Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1772Shape pshapes_len)
    L1772Shape hpos hfoldPS L1772Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1772Bank {x : Fin 6 → ℝ} (hx : x ∈ L1772Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1772TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1773 -/

def L1773Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1773Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1773Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1773Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1773Cert : NLICert6 := mkRad2Cert L1773Lo L1773Hi L1773Cq L1773Wq

def L1773W : Fin 6 → PInt := rad2W L1773Cert

theorem L1773W_le : ∀ i, (L1773Cert.wq i).toQ ≤ (L1773W i).toQ := rad2W_le _

theorem L1773W_nonneg : ∀ i, 0 ≤ (L1773Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1773Wq i).toQ := by fin_cases i <;> norm_num [L1773Wq, QR.toQ]
  exact h

theorem L1773Shape : L1773Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1773Hlo : ∀ i, ((L1773Lo i).toQ : ℝ) ≤ ((L1773Cq i).toQ : ℝ) := by
  intro i
  have h : (L1773Lo i).toQ ≤ (L1773Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1773Hhi : ∀ i, ((L1773Cq i).toQ : ℝ) ≤ ((L1773Hi i).toQ : ℝ) := by
  intro i
  have h : (L1773Cq i).toQ ≤ (L1773Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1773Hwlo : ∀ i, ((L1773Cq i).toQ : ℝ) - ((L1773Lo i).toQ : ℝ) ≤ ((L1773Wq i).toQ : ℝ) := by
  intro i
  have h : (L1773Cq i).toQ - (L1773Lo i).toQ ≤ (L1773Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1773Hwhi : ∀ i, ((L1773Hi i).toQ : ℝ) - ((L1773Cq i).toQ : ℝ) ≤ ((L1773Wq i).toQ : ℝ) := by
  intro i
  have h : (L1773Hi i).toQ - (L1773Cq i).toQ ≤ (L1773Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1773Ctx : NLCtx L1773Cert :=
  mkCtx L1773Cert L1773Hlo L1773Hhi L1773Hwlo L1773Hwhi

/-- **The packed terminal accepts `L1773`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1773Term : pCheckTerm L1773W L1773Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1773TermPos : ∀ x ∈ L1773Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1773Ctx) L1773W_le L1773W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1773Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1773Shape pshapes_len)
    L1773Shape hpos hfoldPS L1773Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1773Bank {x : Fin 6 → ℝ} (hx : x ∈ L1773Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1773TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1774 -/

def L1774Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1774Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1774Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1774Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1774Cert : NLICert6 := mkRad2Cert L1774Lo L1774Hi L1774Cq L1774Wq

def L1774W : Fin 6 → PInt := rad2W L1774Cert

theorem L1774W_le : ∀ i, (L1774Cert.wq i).toQ ≤ (L1774W i).toQ := rad2W_le _

theorem L1774W_nonneg : ∀ i, 0 ≤ (L1774Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1774Wq i).toQ := by fin_cases i <;> norm_num [L1774Wq, QR.toQ]
  exact h

theorem L1774Shape : L1774Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1774Hlo : ∀ i, ((L1774Lo i).toQ : ℝ) ≤ ((L1774Cq i).toQ : ℝ) := by
  intro i
  have h : (L1774Lo i).toQ ≤ (L1774Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1774Hhi : ∀ i, ((L1774Cq i).toQ : ℝ) ≤ ((L1774Hi i).toQ : ℝ) := by
  intro i
  have h : (L1774Cq i).toQ ≤ (L1774Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1774Hwlo : ∀ i, ((L1774Cq i).toQ : ℝ) - ((L1774Lo i).toQ : ℝ) ≤ ((L1774Wq i).toQ : ℝ) := by
  intro i
  have h : (L1774Cq i).toQ - (L1774Lo i).toQ ≤ (L1774Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1774Hwhi : ∀ i, ((L1774Hi i).toQ : ℝ) - ((L1774Cq i).toQ : ℝ) ≤ ((L1774Wq i).toQ : ℝ) := by
  intro i
  have h : (L1774Hi i).toQ - (L1774Cq i).toQ ≤ (L1774Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1774Ctx : NLCtx L1774Cert :=
  mkCtx L1774Cert L1774Hlo L1774Hhi L1774Hwlo L1774Hwhi

/-- **The packed terminal accepts `L1774`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1774Term : pCheckTerm L1774W L1774Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1774TermPos : ∀ x ∈ L1774Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1774Ctx) L1774W_le L1774W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1774Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1774Shape pshapes_len)
    L1774Shape hpos hfoldPS L1774Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1774Bank {x : Fin 6 → ℝ} (hx : x ∈ L1774Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1774TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1775 -/

def L1775Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1775Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1775Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1775Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1775Cert : NLICert6 := mkRad2Cert L1775Lo L1775Hi L1775Cq L1775Wq

def L1775W : Fin 6 → PInt := rad2W L1775Cert

theorem L1775W_le : ∀ i, (L1775Cert.wq i).toQ ≤ (L1775W i).toQ := rad2W_le _

theorem L1775W_nonneg : ∀ i, 0 ≤ (L1775Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1775Wq i).toQ := by fin_cases i <;> norm_num [L1775Wq, QR.toQ]
  exact h

theorem L1775Shape : L1775Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1775Hlo : ∀ i, ((L1775Lo i).toQ : ℝ) ≤ ((L1775Cq i).toQ : ℝ) := by
  intro i
  have h : (L1775Lo i).toQ ≤ (L1775Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1775Hhi : ∀ i, ((L1775Cq i).toQ : ℝ) ≤ ((L1775Hi i).toQ : ℝ) := by
  intro i
  have h : (L1775Cq i).toQ ≤ (L1775Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1775Hwlo : ∀ i, ((L1775Cq i).toQ : ℝ) - ((L1775Lo i).toQ : ℝ) ≤ ((L1775Wq i).toQ : ℝ) := by
  intro i
  have h : (L1775Cq i).toQ - (L1775Lo i).toQ ≤ (L1775Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1775Hwhi : ∀ i, ((L1775Hi i).toQ : ℝ) - ((L1775Cq i).toQ : ℝ) ≤ ((L1775Wq i).toQ : ℝ) := by
  intro i
  have h : (L1775Hi i).toQ - (L1775Cq i).toQ ≤ (L1775Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1775Ctx : NLCtx L1775Cert :=
  mkCtx L1775Cert L1775Hlo L1775Hhi L1775Hwlo L1775Hwhi

/-- **The packed terminal accepts `L1775`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1775Term : pCheckTerm L1775W L1775Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1775TermPos : ∀ x ∈ L1775Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1775Ctx) L1775W_le L1775W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1775Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1775Shape pshapes_len)
    L1775Shape hpos hfoldPS L1775Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1775Bank {x : Fin 6 → ℝ} (hx : x ∈ L1775Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1775TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
