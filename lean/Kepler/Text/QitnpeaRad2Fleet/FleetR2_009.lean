/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_009 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0144 -/

def L0144Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0144Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0144Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0144Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0144Cert : NLICert6 := mkRad2Cert L0144Lo L0144Hi L0144Cq L0144Wq

def L0144W : Fin 6 → PInt := rad2W L0144Cert

theorem L0144W_le : ∀ i, (L0144Cert.wq i).toQ ≤ (L0144W i).toQ := rad2W_le _

theorem L0144W_nonneg : ∀ i, 0 ≤ (L0144Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0144Wq i).toQ := by fin_cases i <;> norm_num [L0144Wq, QR.toQ]
  exact h

theorem L0144Shape : L0144Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0144Hlo : ∀ i, ((L0144Lo i).toQ : ℝ) ≤ ((L0144Cq i).toQ : ℝ) := by
  intro i
  have h : (L0144Lo i).toQ ≤ (L0144Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0144Hhi : ∀ i, ((L0144Cq i).toQ : ℝ) ≤ ((L0144Hi i).toQ : ℝ) := by
  intro i
  have h : (L0144Cq i).toQ ≤ (L0144Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0144Hwlo : ∀ i, ((L0144Cq i).toQ : ℝ) - ((L0144Lo i).toQ : ℝ) ≤ ((L0144Wq i).toQ : ℝ) := by
  intro i
  have h : (L0144Cq i).toQ - (L0144Lo i).toQ ≤ (L0144Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0144Hwhi : ∀ i, ((L0144Hi i).toQ : ℝ) - ((L0144Cq i).toQ : ℝ) ≤ ((L0144Wq i).toQ : ℝ) := by
  intro i
  have h : (L0144Hi i).toQ - (L0144Cq i).toQ ≤ (L0144Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0144Ctx : NLCtx L0144Cert :=
  mkCtx L0144Cert L0144Hlo L0144Hhi L0144Hwlo L0144Hwhi

/-- **The packed terminal accepts `L0144`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0144Term : pCheckTerm L0144W L0144Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0144TermPos : ∀ x ∈ L0144Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0144Ctx) L0144W_le L0144W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0144Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0144Shape pshapes_len)
    L0144Shape hpos hfoldPS L0144Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0144Bank {x : Fin 6 → ℝ} (hx : x ∈ L0144Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0144TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0145 -/

def L0145Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0145Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0145Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0145Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0145Cert : NLICert6 := mkRad2Cert L0145Lo L0145Hi L0145Cq L0145Wq

def L0145W : Fin 6 → PInt := rad2W L0145Cert

theorem L0145W_le : ∀ i, (L0145Cert.wq i).toQ ≤ (L0145W i).toQ := rad2W_le _

theorem L0145W_nonneg : ∀ i, 0 ≤ (L0145Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0145Wq i).toQ := by fin_cases i <;> norm_num [L0145Wq, QR.toQ]
  exact h

theorem L0145Shape : L0145Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0145Hlo : ∀ i, ((L0145Lo i).toQ : ℝ) ≤ ((L0145Cq i).toQ : ℝ) := by
  intro i
  have h : (L0145Lo i).toQ ≤ (L0145Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0145Hhi : ∀ i, ((L0145Cq i).toQ : ℝ) ≤ ((L0145Hi i).toQ : ℝ) := by
  intro i
  have h : (L0145Cq i).toQ ≤ (L0145Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0145Hwlo : ∀ i, ((L0145Cq i).toQ : ℝ) - ((L0145Lo i).toQ : ℝ) ≤ ((L0145Wq i).toQ : ℝ) := by
  intro i
  have h : (L0145Cq i).toQ - (L0145Lo i).toQ ≤ (L0145Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0145Hwhi : ∀ i, ((L0145Hi i).toQ : ℝ) - ((L0145Cq i).toQ : ℝ) ≤ ((L0145Wq i).toQ : ℝ) := by
  intro i
  have h : (L0145Hi i).toQ - (L0145Cq i).toQ ≤ (L0145Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0145Ctx : NLCtx L0145Cert :=
  mkCtx L0145Cert L0145Hlo L0145Hhi L0145Hwlo L0145Hwhi

/-- **The packed terminal accepts `L0145`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0145Term : pCheckTerm L0145W L0145Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0145TermPos : ∀ x ∈ L0145Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0145Ctx) L0145W_le L0145W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0145Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0145Shape pshapes_len)
    L0145Shape hpos hfoldPS L0145Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0145Bank {x : Fin 6 → ℝ} (hx : x ∈ L0145Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0145TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0146 -/

def L0146Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0146Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0146Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0146Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0146Cert : NLICert6 := mkRad2Cert L0146Lo L0146Hi L0146Cq L0146Wq

def L0146W : Fin 6 → PInt := rad2W L0146Cert

theorem L0146W_le : ∀ i, (L0146Cert.wq i).toQ ≤ (L0146W i).toQ := rad2W_le _

theorem L0146W_nonneg : ∀ i, 0 ≤ (L0146Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0146Wq i).toQ := by fin_cases i <;> norm_num [L0146Wq, QR.toQ]
  exact h

theorem L0146Shape : L0146Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0146Hlo : ∀ i, ((L0146Lo i).toQ : ℝ) ≤ ((L0146Cq i).toQ : ℝ) := by
  intro i
  have h : (L0146Lo i).toQ ≤ (L0146Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0146Hhi : ∀ i, ((L0146Cq i).toQ : ℝ) ≤ ((L0146Hi i).toQ : ℝ) := by
  intro i
  have h : (L0146Cq i).toQ ≤ (L0146Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0146Hwlo : ∀ i, ((L0146Cq i).toQ : ℝ) - ((L0146Lo i).toQ : ℝ) ≤ ((L0146Wq i).toQ : ℝ) := by
  intro i
  have h : (L0146Cq i).toQ - (L0146Lo i).toQ ≤ (L0146Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0146Hwhi : ∀ i, ((L0146Hi i).toQ : ℝ) - ((L0146Cq i).toQ : ℝ) ≤ ((L0146Wq i).toQ : ℝ) := by
  intro i
  have h : (L0146Hi i).toQ - (L0146Cq i).toQ ≤ (L0146Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0146Ctx : NLCtx L0146Cert :=
  mkCtx L0146Cert L0146Hlo L0146Hhi L0146Hwlo L0146Hwhi

/-- **The packed terminal accepts `L0146`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0146Term : pCheckTerm L0146W L0146Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0146TermPos : ∀ x ∈ L0146Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0146Ctx) L0146W_le L0146W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0146Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0146Shape pshapes_len)
    L0146Shape hpos hfoldPS L0146Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0146Bank {x : Fin 6 → ℝ} (hx : x ∈ L0146Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0146TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0147 -/

def L0147Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0147Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0147Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0147Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0147Cert : NLICert6 := mkRad2Cert L0147Lo L0147Hi L0147Cq L0147Wq

def L0147W : Fin 6 → PInt := rad2W L0147Cert

theorem L0147W_le : ∀ i, (L0147Cert.wq i).toQ ≤ (L0147W i).toQ := rad2W_le _

theorem L0147W_nonneg : ∀ i, 0 ≤ (L0147Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0147Wq i).toQ := by fin_cases i <;> norm_num [L0147Wq, QR.toQ]
  exact h

theorem L0147Shape : L0147Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0147Hlo : ∀ i, ((L0147Lo i).toQ : ℝ) ≤ ((L0147Cq i).toQ : ℝ) := by
  intro i
  have h : (L0147Lo i).toQ ≤ (L0147Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0147Hhi : ∀ i, ((L0147Cq i).toQ : ℝ) ≤ ((L0147Hi i).toQ : ℝ) := by
  intro i
  have h : (L0147Cq i).toQ ≤ (L0147Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0147Hwlo : ∀ i, ((L0147Cq i).toQ : ℝ) - ((L0147Lo i).toQ : ℝ) ≤ ((L0147Wq i).toQ : ℝ) := by
  intro i
  have h : (L0147Cq i).toQ - (L0147Lo i).toQ ≤ (L0147Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0147Hwhi : ∀ i, ((L0147Hi i).toQ : ℝ) - ((L0147Cq i).toQ : ℝ) ≤ ((L0147Wq i).toQ : ℝ) := by
  intro i
  have h : (L0147Hi i).toQ - (L0147Cq i).toQ ≤ (L0147Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0147Ctx : NLCtx L0147Cert :=
  mkCtx L0147Cert L0147Hlo L0147Hhi L0147Hwlo L0147Hwhi

/-- **The packed terminal accepts `L0147`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0147Term : pCheckTerm L0147W L0147Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0147TermPos : ∀ x ∈ L0147Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0147Ctx) L0147W_le L0147W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0147Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0147Shape pshapes_len)
    L0147Shape hpos hfoldPS L0147Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0147Bank {x : Fin 6 → ℝ} (hx : x ∈ L0147Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0147TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0148 -/

def L0148Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0148Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0148Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0148Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0148Cert : NLICert6 := mkRad2Cert L0148Lo L0148Hi L0148Cq L0148Wq

def L0148W : Fin 6 → PInt := rad2W L0148Cert

theorem L0148W_le : ∀ i, (L0148Cert.wq i).toQ ≤ (L0148W i).toQ := rad2W_le _

theorem L0148W_nonneg : ∀ i, 0 ≤ (L0148Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0148Wq i).toQ := by fin_cases i <;> norm_num [L0148Wq, QR.toQ]
  exact h

theorem L0148Shape : L0148Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0148Hlo : ∀ i, ((L0148Lo i).toQ : ℝ) ≤ ((L0148Cq i).toQ : ℝ) := by
  intro i
  have h : (L0148Lo i).toQ ≤ (L0148Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0148Hhi : ∀ i, ((L0148Cq i).toQ : ℝ) ≤ ((L0148Hi i).toQ : ℝ) := by
  intro i
  have h : (L0148Cq i).toQ ≤ (L0148Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0148Hwlo : ∀ i, ((L0148Cq i).toQ : ℝ) - ((L0148Lo i).toQ : ℝ) ≤ ((L0148Wq i).toQ : ℝ) := by
  intro i
  have h : (L0148Cq i).toQ - (L0148Lo i).toQ ≤ (L0148Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0148Hwhi : ∀ i, ((L0148Hi i).toQ : ℝ) - ((L0148Cq i).toQ : ℝ) ≤ ((L0148Wq i).toQ : ℝ) := by
  intro i
  have h : (L0148Hi i).toQ - (L0148Cq i).toQ ≤ (L0148Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0148Ctx : NLCtx L0148Cert :=
  mkCtx L0148Cert L0148Hlo L0148Hhi L0148Hwlo L0148Hwhi

/-- **The packed terminal accepts `L0148`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0148Term : pCheckTerm L0148W L0148Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0148TermPos : ∀ x ∈ L0148Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0148Ctx) L0148W_le L0148W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0148Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0148Shape pshapes_len)
    L0148Shape hpos hfoldPS L0148Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0148Bank {x : Fin 6 → ℝ} (hx : x ∈ L0148Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0148TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0149 -/

def L0149Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0149Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0149Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0149Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0149Cert : NLICert6 := mkRad2Cert L0149Lo L0149Hi L0149Cq L0149Wq

def L0149W : Fin 6 → PInt := rad2W L0149Cert

theorem L0149W_le : ∀ i, (L0149Cert.wq i).toQ ≤ (L0149W i).toQ := rad2W_le _

theorem L0149W_nonneg : ∀ i, 0 ≤ (L0149Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0149Wq i).toQ := by fin_cases i <;> norm_num [L0149Wq, QR.toQ]
  exact h

theorem L0149Shape : L0149Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0149Hlo : ∀ i, ((L0149Lo i).toQ : ℝ) ≤ ((L0149Cq i).toQ : ℝ) := by
  intro i
  have h : (L0149Lo i).toQ ≤ (L0149Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0149Hhi : ∀ i, ((L0149Cq i).toQ : ℝ) ≤ ((L0149Hi i).toQ : ℝ) := by
  intro i
  have h : (L0149Cq i).toQ ≤ (L0149Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0149Hwlo : ∀ i, ((L0149Cq i).toQ : ℝ) - ((L0149Lo i).toQ : ℝ) ≤ ((L0149Wq i).toQ : ℝ) := by
  intro i
  have h : (L0149Cq i).toQ - (L0149Lo i).toQ ≤ (L0149Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0149Hwhi : ∀ i, ((L0149Hi i).toQ : ℝ) - ((L0149Cq i).toQ : ℝ) ≤ ((L0149Wq i).toQ : ℝ) := by
  intro i
  have h : (L0149Hi i).toQ - (L0149Cq i).toQ ≤ (L0149Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0149Ctx : NLCtx L0149Cert :=
  mkCtx L0149Cert L0149Hlo L0149Hhi L0149Hwlo L0149Hwhi

/-- **The packed terminal accepts `L0149`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0149Term : pCheckTerm L0149W L0149Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0149TermPos : ∀ x ∈ L0149Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0149Ctx) L0149W_le L0149W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0149Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0149Shape pshapes_len)
    L0149Shape hpos hfoldPS L0149Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0149Bank {x : Fin 6 → ℝ} (hx : x ∈ L0149Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0149TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0150 -/

def L0150Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0150Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0150Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(82897 : Int), 39999⟩, ⟨(402897 : Int), 199999⟩]
def L0150Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0150Cert : NLICert6 := mkRad2Cert L0150Lo L0150Hi L0150Cq L0150Wq

def L0150W : Fin 6 → PInt := rad2W L0150Cert

theorem L0150W_le : ∀ i, (L0150Cert.wq i).toQ ≤ (L0150W i).toQ := rad2W_le _

theorem L0150W_nonneg : ∀ i, 0 ≤ (L0150Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0150Wq i).toQ := by fin_cases i <;> norm_num [L0150Wq, QR.toQ]
  exact h

theorem L0150Shape : L0150Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0150Hlo : ∀ i, ((L0150Lo i).toQ : ℝ) ≤ ((L0150Cq i).toQ : ℝ) := by
  intro i
  have h : (L0150Lo i).toQ ≤ (L0150Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0150Hhi : ∀ i, ((L0150Cq i).toQ : ℝ) ≤ ((L0150Hi i).toQ : ℝ) := by
  intro i
  have h : (L0150Cq i).toQ ≤ (L0150Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0150Hwlo : ∀ i, ((L0150Cq i).toQ : ℝ) - ((L0150Lo i).toQ : ℝ) ≤ ((L0150Wq i).toQ : ℝ) := by
  intro i
  have h : (L0150Cq i).toQ - (L0150Lo i).toQ ≤ (L0150Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0150Hwhi : ∀ i, ((L0150Hi i).toQ : ℝ) - ((L0150Cq i).toQ : ℝ) ≤ ((L0150Wq i).toQ : ℝ) := by
  intro i
  have h : (L0150Hi i).toQ - (L0150Cq i).toQ ≤ (L0150Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0150Ctx : NLCtx L0150Cert :=
  mkCtx L0150Cert L0150Hlo L0150Hhi L0150Hwlo L0150Hwhi

/-- **The packed terminal accepts `L0150`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0150Term : pCheckTerm L0150W L0150Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0150TermPos : ∀ x ∈ L0150Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0150Ctx) L0150W_le L0150W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0150Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0150Shape pshapes_len)
    L0150Shape hpos hfoldPS L0150Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0150Bank {x : Fin 6 → ℝ} (hx : x ∈ L0150Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0150TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0151 -/

def L0151Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(208691 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0151Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0151Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(420279 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0151Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0151Cert : NLICert6 := mkRad2Cert L0151Lo L0151Hi L0151Cq L0151Wq

def L0151W : Fin 6 → PInt := rad2W L0151Cert

theorem L0151W_le : ∀ i, (L0151Cert.wq i).toQ ≤ (L0151W i).toQ := rad2W_le _

theorem L0151W_nonneg : ∀ i, 0 ≤ (L0151Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0151Wq i).toQ := by fin_cases i <;> norm_num [L0151Wq, QR.toQ]
  exact h

theorem L0151Shape : L0151Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0151Hlo : ∀ i, ((L0151Lo i).toQ : ℝ) ≤ ((L0151Cq i).toQ : ℝ) := by
  intro i
  have h : (L0151Lo i).toQ ≤ (L0151Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0151Hhi : ∀ i, ((L0151Cq i).toQ : ℝ) ≤ ((L0151Hi i).toQ : ℝ) := by
  intro i
  have h : (L0151Cq i).toQ ≤ (L0151Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0151Hwlo : ∀ i, ((L0151Cq i).toQ : ℝ) - ((L0151Lo i).toQ : ℝ) ≤ ((L0151Wq i).toQ : ℝ) := by
  intro i
  have h : (L0151Cq i).toQ - (L0151Lo i).toQ ≤ (L0151Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0151Hwhi : ∀ i, ((L0151Hi i).toQ : ℝ) - ((L0151Cq i).toQ : ℝ) ≤ ((L0151Wq i).toQ : ℝ) := by
  intro i
  have h : (L0151Hi i).toQ - (L0151Cq i).toQ ≤ (L0151Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0151Ctx : NLCtx L0151Cert :=
  mkCtx L0151Cert L0151Hlo L0151Hhi L0151Hwlo L0151Hwhi

/-- **The packed terminal accepts `L0151`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0151Term : pCheckTerm L0151W L0151Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0151TermPos : ∀ x ∈ L0151Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0151Ctx) L0151W_le L0151W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0151Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0151Shape pshapes_len)
    L0151Shape hpos hfoldPS L0151Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0151Bank {x : Fin 6 → ℝ} (hx : x ∈ L0151Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0151TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0152 -/

def L0152Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0152Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0152Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0152Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0152Cert : NLICert6 := mkRad2Cert L0152Lo L0152Hi L0152Cq L0152Wq

def L0152W : Fin 6 → PInt := rad2W L0152Cert

theorem L0152W_le : ∀ i, (L0152Cert.wq i).toQ ≤ (L0152W i).toQ := rad2W_le _

theorem L0152W_nonneg : ∀ i, 0 ≤ (L0152Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0152Wq i).toQ := by fin_cases i <;> norm_num [L0152Wq, QR.toQ]
  exact h

theorem L0152Shape : L0152Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0152Hlo : ∀ i, ((L0152Lo i).toQ : ℝ) ≤ ((L0152Cq i).toQ : ℝ) := by
  intro i
  have h : (L0152Lo i).toQ ≤ (L0152Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0152Hhi : ∀ i, ((L0152Cq i).toQ : ℝ) ≤ ((L0152Hi i).toQ : ℝ) := by
  intro i
  have h : (L0152Cq i).toQ ≤ (L0152Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0152Hwlo : ∀ i, ((L0152Cq i).toQ : ℝ) - ((L0152Lo i).toQ : ℝ) ≤ ((L0152Wq i).toQ : ℝ) := by
  intro i
  have h : (L0152Cq i).toQ - (L0152Lo i).toQ ≤ (L0152Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0152Hwhi : ∀ i, ((L0152Hi i).toQ : ℝ) - ((L0152Cq i).toQ : ℝ) ≤ ((L0152Wq i).toQ : ℝ) := by
  intro i
  have h : (L0152Hi i).toQ - (L0152Cq i).toQ ≤ (L0152Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0152Ctx : NLCtx L0152Cert :=
  mkCtx L0152Cert L0152Hlo L0152Hhi L0152Hwlo L0152Hwhi

/-- **The packed terminal accepts `L0152`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0152Term : pCheckTerm L0152W L0152Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0152TermPos : ∀ x ∈ L0152Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0152Ctx) L0152W_le L0152W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0152Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0152Shape pshapes_len)
    L0152Shape hpos hfoldPS L0152Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0152Bank {x : Fin 6 → ℝ} (hx : x ∈ L0152Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0152TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0153 -/

def L0153Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0153Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0153Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0153Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0153Cert : NLICert6 := mkRad2Cert L0153Lo L0153Hi L0153Cq L0153Wq

def L0153W : Fin 6 → PInt := rad2W L0153Cert

theorem L0153W_le : ∀ i, (L0153Cert.wq i).toQ ≤ (L0153W i).toQ := rad2W_le _

theorem L0153W_nonneg : ∀ i, 0 ≤ (L0153Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0153Wq i).toQ := by fin_cases i <;> norm_num [L0153Wq, QR.toQ]
  exact h

theorem L0153Shape : L0153Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0153Hlo : ∀ i, ((L0153Lo i).toQ : ℝ) ≤ ((L0153Cq i).toQ : ℝ) := by
  intro i
  have h : (L0153Lo i).toQ ≤ (L0153Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0153Hhi : ∀ i, ((L0153Cq i).toQ : ℝ) ≤ ((L0153Hi i).toQ : ℝ) := by
  intro i
  have h : (L0153Cq i).toQ ≤ (L0153Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0153Hwlo : ∀ i, ((L0153Cq i).toQ : ℝ) - ((L0153Lo i).toQ : ℝ) ≤ ((L0153Wq i).toQ : ℝ) := by
  intro i
  have h : (L0153Cq i).toQ - (L0153Lo i).toQ ≤ (L0153Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0153Hwhi : ∀ i, ((L0153Hi i).toQ : ℝ) - ((L0153Cq i).toQ : ℝ) ≤ ((L0153Wq i).toQ : ℝ) := by
  intro i
  have h : (L0153Hi i).toQ - (L0153Cq i).toQ ≤ (L0153Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0153Ctx : NLCtx L0153Cert :=
  mkCtx L0153Cert L0153Hlo L0153Hhi L0153Hwlo L0153Hwhi

/-- **The packed terminal accepts `L0153`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0153Term : pCheckTerm L0153W L0153Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0153TermPos : ∀ x ∈ L0153Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0153Ctx) L0153W_le L0153W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0153Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0153Shape pshapes_len)
    L0153Shape hpos hfoldPS L0153Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0153Bank {x : Fin 6 → ℝ} (hx : x ∈ L0153Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0153TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0154 -/

def L0154Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0154Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0154Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0154Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0154Cert : NLICert6 := mkRad2Cert L0154Lo L0154Hi L0154Cq L0154Wq

def L0154W : Fin 6 → PInt := rad2W L0154Cert

theorem L0154W_le : ∀ i, (L0154Cert.wq i).toQ ≤ (L0154W i).toQ := rad2W_le _

theorem L0154W_nonneg : ∀ i, 0 ≤ (L0154Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0154Wq i).toQ := by fin_cases i <;> norm_num [L0154Wq, QR.toQ]
  exact h

theorem L0154Shape : L0154Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0154Hlo : ∀ i, ((L0154Lo i).toQ : ℝ) ≤ ((L0154Cq i).toQ : ℝ) := by
  intro i
  have h : (L0154Lo i).toQ ≤ (L0154Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0154Hhi : ∀ i, ((L0154Cq i).toQ : ℝ) ≤ ((L0154Hi i).toQ : ℝ) := by
  intro i
  have h : (L0154Cq i).toQ ≤ (L0154Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0154Hwlo : ∀ i, ((L0154Cq i).toQ : ℝ) - ((L0154Lo i).toQ : ℝ) ≤ ((L0154Wq i).toQ : ℝ) := by
  intro i
  have h : (L0154Cq i).toQ - (L0154Lo i).toQ ≤ (L0154Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0154Hwhi : ∀ i, ((L0154Hi i).toQ : ℝ) - ((L0154Cq i).toQ : ℝ) ≤ ((L0154Wq i).toQ : ℝ) := by
  intro i
  have h : (L0154Hi i).toQ - (L0154Cq i).toQ ≤ (L0154Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0154Ctx : NLCtx L0154Cert :=
  mkCtx L0154Cert L0154Hlo L0154Hhi L0154Hwlo L0154Hwhi

/-- **The packed terminal accepts `L0154`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0154Term : pCheckTerm L0154W L0154Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0154TermPos : ∀ x ∈ L0154Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0154Ctx) L0154W_le L0154W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0154Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0154Shape pshapes_len)
    L0154Shape hpos hfoldPS L0154Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0154Bank {x : Fin 6 → ℝ} (hx : x ∈ L0154Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0154TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0155 -/

def L0155Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0155Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0155Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0155Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0155Cert : NLICert6 := mkRad2Cert L0155Lo L0155Hi L0155Cq L0155Wq

def L0155W : Fin 6 → PInt := rad2W L0155Cert

theorem L0155W_le : ∀ i, (L0155Cert.wq i).toQ ≤ (L0155W i).toQ := rad2W_le _

theorem L0155W_nonneg : ∀ i, 0 ≤ (L0155Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0155Wq i).toQ := by fin_cases i <;> norm_num [L0155Wq, QR.toQ]
  exact h

theorem L0155Shape : L0155Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0155Hlo : ∀ i, ((L0155Lo i).toQ : ℝ) ≤ ((L0155Cq i).toQ : ℝ) := by
  intro i
  have h : (L0155Lo i).toQ ≤ (L0155Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0155Hhi : ∀ i, ((L0155Cq i).toQ : ℝ) ≤ ((L0155Hi i).toQ : ℝ) := by
  intro i
  have h : (L0155Cq i).toQ ≤ (L0155Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0155Hwlo : ∀ i, ((L0155Cq i).toQ : ℝ) - ((L0155Lo i).toQ : ℝ) ≤ ((L0155Wq i).toQ : ℝ) := by
  intro i
  have h : (L0155Cq i).toQ - (L0155Lo i).toQ ≤ (L0155Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0155Hwhi : ∀ i, ((L0155Hi i).toQ : ℝ) - ((L0155Cq i).toQ : ℝ) ≤ ((L0155Wq i).toQ : ℝ) := by
  intro i
  have h : (L0155Hi i).toQ - (L0155Cq i).toQ ≤ (L0155Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0155Ctx : NLCtx L0155Cert :=
  mkCtx L0155Cert L0155Hlo L0155Hhi L0155Hwlo L0155Hwhi

/-- **The packed terminal accepts `L0155`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0155Term : pCheckTerm L0155W L0155Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0155TermPos : ∀ x ∈ L0155Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0155Ctx) L0155W_le L0155W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0155Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0155Shape pshapes_len)
    L0155Shape hpos hfoldPS L0155Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0155Bank {x : Fin 6 → ℝ} (hx : x ∈ L0155Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0155TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0156 -/

def L0156Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0156Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0156Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0156Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0156Cert : NLICert6 := mkRad2Cert L0156Lo L0156Hi L0156Cq L0156Wq

def L0156W : Fin 6 → PInt := rad2W L0156Cert

theorem L0156W_le : ∀ i, (L0156Cert.wq i).toQ ≤ (L0156W i).toQ := rad2W_le _

theorem L0156W_nonneg : ∀ i, 0 ≤ (L0156Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0156Wq i).toQ := by fin_cases i <;> norm_num [L0156Wq, QR.toQ]
  exact h

theorem L0156Shape : L0156Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0156Hlo : ∀ i, ((L0156Lo i).toQ : ℝ) ≤ ((L0156Cq i).toQ : ℝ) := by
  intro i
  have h : (L0156Lo i).toQ ≤ (L0156Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0156Hhi : ∀ i, ((L0156Cq i).toQ : ℝ) ≤ ((L0156Hi i).toQ : ℝ) := by
  intro i
  have h : (L0156Cq i).toQ ≤ (L0156Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0156Hwlo : ∀ i, ((L0156Cq i).toQ : ℝ) - ((L0156Lo i).toQ : ℝ) ≤ ((L0156Wq i).toQ : ℝ) := by
  intro i
  have h : (L0156Cq i).toQ - (L0156Lo i).toQ ≤ (L0156Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0156Hwhi : ∀ i, ((L0156Hi i).toQ : ℝ) - ((L0156Cq i).toQ : ℝ) ≤ ((L0156Wq i).toQ : ℝ) := by
  intro i
  have h : (L0156Hi i).toQ - (L0156Cq i).toQ ≤ (L0156Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0156Ctx : NLCtx L0156Cert :=
  mkCtx L0156Cert L0156Hlo L0156Hhi L0156Hwlo L0156Hwhi

/-- **The packed terminal accepts `L0156`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0156Term : pCheckTerm L0156W L0156Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0156TermPos : ∀ x ∈ L0156Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0156Ctx) L0156W_le L0156W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0156Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0156Shape pshapes_len)
    L0156Shape hpos hfoldPS L0156Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0156Bank {x : Fin 6 → ℝ} (hx : x ∈ L0156Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0156TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0157 -/

def L0157Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0157Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0157Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(82897 : Int), 39999⟩, ⟨(402897 : Int), 199999⟩]
def L0157Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0157Cert : NLICert6 := mkRad2Cert L0157Lo L0157Hi L0157Cq L0157Wq

def L0157W : Fin 6 → PInt := rad2W L0157Cert

theorem L0157W_le : ∀ i, (L0157Cert.wq i).toQ ≤ (L0157W i).toQ := rad2W_le _

theorem L0157W_nonneg : ∀ i, 0 ≤ (L0157Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0157Wq i).toQ := by fin_cases i <;> norm_num [L0157Wq, QR.toQ]
  exact h

theorem L0157Shape : L0157Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0157Hlo : ∀ i, ((L0157Lo i).toQ : ℝ) ≤ ((L0157Cq i).toQ : ℝ) := by
  intro i
  have h : (L0157Lo i).toQ ≤ (L0157Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0157Hhi : ∀ i, ((L0157Cq i).toQ : ℝ) ≤ ((L0157Hi i).toQ : ℝ) := by
  intro i
  have h : (L0157Cq i).toQ ≤ (L0157Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0157Hwlo : ∀ i, ((L0157Cq i).toQ : ℝ) - ((L0157Lo i).toQ : ℝ) ≤ ((L0157Wq i).toQ : ℝ) := by
  intro i
  have h : (L0157Cq i).toQ - (L0157Lo i).toQ ≤ (L0157Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0157Hwhi : ∀ i, ((L0157Hi i).toQ : ℝ) - ((L0157Cq i).toQ : ℝ) ≤ ((L0157Wq i).toQ : ℝ) := by
  intro i
  have h : (L0157Hi i).toQ - (L0157Cq i).toQ ≤ (L0157Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0157Ctx : NLCtx L0157Cert :=
  mkCtx L0157Cert L0157Hlo L0157Hhi L0157Hwlo L0157Hwhi

/-- **The packed terminal accepts `L0157`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0157Term : pCheckTerm L0157W L0157Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0157TermPos : ∀ x ∈ L0157Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0157Ctx) L0157W_le L0157W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0157Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0157Shape pshapes_len)
    L0157Shape hpos hfoldPS L0157Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0157Bank {x : Fin 6 → ℝ} (hx : x ∈ L0157Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0157TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0158 -/

def L0158Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(208691 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0158Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0158Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(420279 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0158Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0158Cert : NLICert6 := mkRad2Cert L0158Lo L0158Hi L0158Cq L0158Wq

def L0158W : Fin 6 → PInt := rad2W L0158Cert

theorem L0158W_le : ∀ i, (L0158Cert.wq i).toQ ≤ (L0158W i).toQ := rad2W_le _

theorem L0158W_nonneg : ∀ i, 0 ≤ (L0158Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0158Wq i).toQ := by fin_cases i <;> norm_num [L0158Wq, QR.toQ]
  exact h

theorem L0158Shape : L0158Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0158Hlo : ∀ i, ((L0158Lo i).toQ : ℝ) ≤ ((L0158Cq i).toQ : ℝ) := by
  intro i
  have h : (L0158Lo i).toQ ≤ (L0158Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0158Hhi : ∀ i, ((L0158Cq i).toQ : ℝ) ≤ ((L0158Hi i).toQ : ℝ) := by
  intro i
  have h : (L0158Cq i).toQ ≤ (L0158Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0158Hwlo : ∀ i, ((L0158Cq i).toQ : ℝ) - ((L0158Lo i).toQ : ℝ) ≤ ((L0158Wq i).toQ : ℝ) := by
  intro i
  have h : (L0158Cq i).toQ - (L0158Lo i).toQ ≤ (L0158Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0158Hwhi : ∀ i, ((L0158Hi i).toQ : ℝ) - ((L0158Cq i).toQ : ℝ) ≤ ((L0158Wq i).toQ : ℝ) := by
  intro i
  have h : (L0158Hi i).toQ - (L0158Cq i).toQ ≤ (L0158Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0158Ctx : NLCtx L0158Cert :=
  mkCtx L0158Cert L0158Hlo L0158Hhi L0158Hwlo L0158Hwhi

/-- **The packed terminal accepts `L0158`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0158Term : pCheckTerm L0158W L0158Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0158TermPos : ∀ x ∈ L0158Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0158Ctx) L0158W_le L0158W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0158Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0158Shape pshapes_len)
    L0158Shape hpos hfoldPS L0158Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0158Bank {x : Fin 6 → ℝ} (hx : x ∈ L0158Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0158TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0159 -/

def L0159Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0159Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0159Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0159Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0159Cert : NLICert6 := mkRad2Cert L0159Lo L0159Hi L0159Cq L0159Wq

def L0159W : Fin 6 → PInt := rad2W L0159Cert

theorem L0159W_le : ∀ i, (L0159Cert.wq i).toQ ≤ (L0159W i).toQ := rad2W_le _

theorem L0159W_nonneg : ∀ i, 0 ≤ (L0159Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0159Wq i).toQ := by fin_cases i <;> norm_num [L0159Wq, QR.toQ]
  exact h

theorem L0159Shape : L0159Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0159Hlo : ∀ i, ((L0159Lo i).toQ : ℝ) ≤ ((L0159Cq i).toQ : ℝ) := by
  intro i
  have h : (L0159Lo i).toQ ≤ (L0159Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0159Hhi : ∀ i, ((L0159Cq i).toQ : ℝ) ≤ ((L0159Hi i).toQ : ℝ) := by
  intro i
  have h : (L0159Cq i).toQ ≤ (L0159Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0159Hwlo : ∀ i, ((L0159Cq i).toQ : ℝ) - ((L0159Lo i).toQ : ℝ) ≤ ((L0159Wq i).toQ : ℝ) := by
  intro i
  have h : (L0159Cq i).toQ - (L0159Lo i).toQ ≤ (L0159Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0159Hwhi : ∀ i, ((L0159Hi i).toQ : ℝ) - ((L0159Cq i).toQ : ℝ) ≤ ((L0159Wq i).toQ : ℝ) := by
  intro i
  have h : (L0159Hi i).toQ - (L0159Cq i).toQ ≤ (L0159Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0159Ctx : NLCtx L0159Cert :=
  mkCtx L0159Cert L0159Hlo L0159Hhi L0159Hwlo L0159Hwhi

/-- **The packed terminal accepts `L0159`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0159Term : pCheckTerm L0159W L0159Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0159TermPos : ∀ x ∈ L0159Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0159Ctx) L0159W_le L0159W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0159Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0159Shape pshapes_len)
    L0159Shape hpos hfoldPS L0159Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0159Bank {x : Fin 6 → ℝ} (hx : x ∈ L0159Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0159TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
