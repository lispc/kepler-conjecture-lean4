/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_134 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2144 -/

def L2144Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2144Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2144Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2144Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2144Cert : NLICert6 := mkRad2Cert L2144Lo L2144Hi L2144Cq L2144Wq

def L2144W : Fin 6 → PInt := rad2W L2144Cert

theorem L2144W_le : ∀ i, (L2144Cert.wq i).toQ ≤ (L2144W i).toQ := rad2W_le _

theorem L2144W_nonneg : ∀ i, 0 ≤ (L2144Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2144Wq i).toQ := by fin_cases i <;> norm_num [L2144Wq, QR.toQ]
  exact h

theorem L2144Shape : L2144Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2144Hlo : ∀ i, ((L2144Lo i).toQ : ℝ) ≤ ((L2144Cq i).toQ : ℝ) := by
  intro i
  have h : (L2144Lo i).toQ ≤ (L2144Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2144Hhi : ∀ i, ((L2144Cq i).toQ : ℝ) ≤ ((L2144Hi i).toQ : ℝ) := by
  intro i
  have h : (L2144Cq i).toQ ≤ (L2144Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2144Hwlo : ∀ i, ((L2144Cq i).toQ : ℝ) - ((L2144Lo i).toQ : ℝ) ≤ ((L2144Wq i).toQ : ℝ) := by
  intro i
  have h : (L2144Cq i).toQ - (L2144Lo i).toQ ≤ (L2144Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2144Hwhi : ∀ i, ((L2144Hi i).toQ : ℝ) - ((L2144Cq i).toQ : ℝ) ≤ ((L2144Wq i).toQ : ℝ) := by
  intro i
  have h : (L2144Hi i).toQ - (L2144Cq i).toQ ≤ (L2144Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2144Ctx : NLCtx L2144Cert :=
  mkCtx L2144Cert L2144Hlo L2144Hhi L2144Hwlo L2144Hwhi

/-- **The packed terminal accepts `L2144`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2144Term : pCheckTerm L2144W L2144Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2144TermPos : ∀ x ∈ L2144Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2144Ctx) L2144W_le L2144W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2144Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2144Shape pshapes_len)
    L2144Shape hpos hfoldPS L2144Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2144Bank {x : Fin 6 → ℝ} (hx : x ∈ L2144Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2144TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2145 -/

def L2145Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2145Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2145Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2145Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2145Cert : NLICert6 := mkRad2Cert L2145Lo L2145Hi L2145Cq L2145Wq

def L2145W : Fin 6 → PInt := rad2W L2145Cert

theorem L2145W_le : ∀ i, (L2145Cert.wq i).toQ ≤ (L2145W i).toQ := rad2W_le _

theorem L2145W_nonneg : ∀ i, 0 ≤ (L2145Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2145Wq i).toQ := by fin_cases i <;> norm_num [L2145Wq, QR.toQ]
  exact h

theorem L2145Shape : L2145Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2145Hlo : ∀ i, ((L2145Lo i).toQ : ℝ) ≤ ((L2145Cq i).toQ : ℝ) := by
  intro i
  have h : (L2145Lo i).toQ ≤ (L2145Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2145Hhi : ∀ i, ((L2145Cq i).toQ : ℝ) ≤ ((L2145Hi i).toQ : ℝ) := by
  intro i
  have h : (L2145Cq i).toQ ≤ (L2145Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2145Hwlo : ∀ i, ((L2145Cq i).toQ : ℝ) - ((L2145Lo i).toQ : ℝ) ≤ ((L2145Wq i).toQ : ℝ) := by
  intro i
  have h : (L2145Cq i).toQ - (L2145Lo i).toQ ≤ (L2145Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2145Hwhi : ∀ i, ((L2145Hi i).toQ : ℝ) - ((L2145Cq i).toQ : ℝ) ≤ ((L2145Wq i).toQ : ℝ) := by
  intro i
  have h : (L2145Hi i).toQ - (L2145Cq i).toQ ≤ (L2145Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2145Ctx : NLCtx L2145Cert :=
  mkCtx L2145Cert L2145Hlo L2145Hhi L2145Hwlo L2145Hwhi

/-- **The packed terminal accepts `L2145`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2145Term : pCheckTerm L2145W L2145Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2145TermPos : ∀ x ∈ L2145Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2145Ctx) L2145W_le L2145W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2145Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2145Shape pshapes_len)
    L2145Shape hpos hfoldPS L2145Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2145Bank {x : Fin 6 → ℝ} (hx : x ∈ L2145Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2145TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2146 -/

def L2146Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2146Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L2146Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2146Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2146Cert : NLICert6 := mkRad2Cert L2146Lo L2146Hi L2146Cq L2146Wq

def L2146W : Fin 6 → PInt := rad2W L2146Cert

theorem L2146W_le : ∀ i, (L2146Cert.wq i).toQ ≤ (L2146W i).toQ := rad2W_le _

theorem L2146W_nonneg : ∀ i, 0 ≤ (L2146Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2146Wq i).toQ := by fin_cases i <;> norm_num [L2146Wq, QR.toQ]
  exact h

theorem L2146Shape : L2146Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2146Hlo : ∀ i, ((L2146Lo i).toQ : ℝ) ≤ ((L2146Cq i).toQ : ℝ) := by
  intro i
  have h : (L2146Lo i).toQ ≤ (L2146Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2146Hhi : ∀ i, ((L2146Cq i).toQ : ℝ) ≤ ((L2146Hi i).toQ : ℝ) := by
  intro i
  have h : (L2146Cq i).toQ ≤ (L2146Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2146Hwlo : ∀ i, ((L2146Cq i).toQ : ℝ) - ((L2146Lo i).toQ : ℝ) ≤ ((L2146Wq i).toQ : ℝ) := by
  intro i
  have h : (L2146Cq i).toQ - (L2146Lo i).toQ ≤ (L2146Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2146Hwhi : ∀ i, ((L2146Hi i).toQ : ℝ) - ((L2146Cq i).toQ : ℝ) ≤ ((L2146Wq i).toQ : ℝ) := by
  intro i
  have h : (L2146Hi i).toQ - (L2146Cq i).toQ ≤ (L2146Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2146Ctx : NLCtx L2146Cert :=
  mkCtx L2146Cert L2146Hlo L2146Hhi L2146Hwlo L2146Hwhi

/-- **The packed terminal accepts `L2146`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2146Term : pCheckTerm L2146W L2146Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2146TermPos : ∀ x ∈ L2146Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2146Ctx) L2146W_le L2146W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2146Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2146Shape pshapes_len)
    L2146Shape hpos hfoldPS L2146Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2146Bank {x : Fin 6 → ℝ} (hx : x ∈ L2146Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2146TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2147 -/

def L2147Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2147Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L2147Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2147Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2147Cert : NLICert6 := mkRad2Cert L2147Lo L2147Hi L2147Cq L2147Wq

def L2147W : Fin 6 → PInt := rad2W L2147Cert

theorem L2147W_le : ∀ i, (L2147Cert.wq i).toQ ≤ (L2147W i).toQ := rad2W_le _

theorem L2147W_nonneg : ∀ i, 0 ≤ (L2147Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2147Wq i).toQ := by fin_cases i <;> norm_num [L2147Wq, QR.toQ]
  exact h

theorem L2147Shape : L2147Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2147Hlo : ∀ i, ((L2147Lo i).toQ : ℝ) ≤ ((L2147Cq i).toQ : ℝ) := by
  intro i
  have h : (L2147Lo i).toQ ≤ (L2147Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2147Hhi : ∀ i, ((L2147Cq i).toQ : ℝ) ≤ ((L2147Hi i).toQ : ℝ) := by
  intro i
  have h : (L2147Cq i).toQ ≤ (L2147Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2147Hwlo : ∀ i, ((L2147Cq i).toQ : ℝ) - ((L2147Lo i).toQ : ℝ) ≤ ((L2147Wq i).toQ : ℝ) := by
  intro i
  have h : (L2147Cq i).toQ - (L2147Lo i).toQ ≤ (L2147Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2147Hwhi : ∀ i, ((L2147Hi i).toQ : ℝ) - ((L2147Cq i).toQ : ℝ) ≤ ((L2147Wq i).toQ : ℝ) := by
  intro i
  have h : (L2147Hi i).toQ - (L2147Cq i).toQ ≤ (L2147Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2147Ctx : NLCtx L2147Cert :=
  mkCtx L2147Cert L2147Hlo L2147Hhi L2147Hwlo L2147Hwhi

/-- **The packed terminal accepts `L2147`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2147Term : pCheckTerm L2147W L2147Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2147TermPos : ∀ x ∈ L2147Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2147Ctx) L2147W_le L2147W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2147Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2147Shape pshapes_len)
    L2147Shape hpos hfoldPS L2147Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2147Bank {x : Fin 6 → ℝ} (hx : x ∈ L2147Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2147TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2148 -/

def L2148Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2148Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2148Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2148Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2148Cert : NLICert6 := mkRad2Cert L2148Lo L2148Hi L2148Cq L2148Wq

def L2148W : Fin 6 → PInt := rad2W L2148Cert

theorem L2148W_le : ∀ i, (L2148Cert.wq i).toQ ≤ (L2148W i).toQ := rad2W_le _

theorem L2148W_nonneg : ∀ i, 0 ≤ (L2148Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2148Wq i).toQ := by fin_cases i <;> norm_num [L2148Wq, QR.toQ]
  exact h

theorem L2148Shape : L2148Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2148Hlo : ∀ i, ((L2148Lo i).toQ : ℝ) ≤ ((L2148Cq i).toQ : ℝ) := by
  intro i
  have h : (L2148Lo i).toQ ≤ (L2148Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2148Hhi : ∀ i, ((L2148Cq i).toQ : ℝ) ≤ ((L2148Hi i).toQ : ℝ) := by
  intro i
  have h : (L2148Cq i).toQ ≤ (L2148Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2148Hwlo : ∀ i, ((L2148Cq i).toQ : ℝ) - ((L2148Lo i).toQ : ℝ) ≤ ((L2148Wq i).toQ : ℝ) := by
  intro i
  have h : (L2148Cq i).toQ - (L2148Lo i).toQ ≤ (L2148Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2148Hwhi : ∀ i, ((L2148Hi i).toQ : ℝ) - ((L2148Cq i).toQ : ℝ) ≤ ((L2148Wq i).toQ : ℝ) := by
  intro i
  have h : (L2148Hi i).toQ - (L2148Cq i).toQ ≤ (L2148Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2148Ctx : NLCtx L2148Cert :=
  mkCtx L2148Cert L2148Hlo L2148Hhi L2148Hwlo L2148Hwhi

/-- **The packed terminal accepts `L2148`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2148Term : pCheckTerm L2148W L2148Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2148TermPos : ∀ x ∈ L2148Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2148Ctx) L2148W_le L2148W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2148Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2148Shape pshapes_len)
    L2148Shape hpos hfoldPS L2148Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2148Bank {x : Fin 6 → ℝ} (hx : x ∈ L2148Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2148TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2149 -/

def L2149Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2149Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2149Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2149Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2149Cert : NLICert6 := mkRad2Cert L2149Lo L2149Hi L2149Cq L2149Wq

def L2149W : Fin 6 → PInt := rad2W L2149Cert

theorem L2149W_le : ∀ i, (L2149Cert.wq i).toQ ≤ (L2149W i).toQ := rad2W_le _

theorem L2149W_nonneg : ∀ i, 0 ≤ (L2149Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2149Wq i).toQ := by fin_cases i <;> norm_num [L2149Wq, QR.toQ]
  exact h

theorem L2149Shape : L2149Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2149Hlo : ∀ i, ((L2149Lo i).toQ : ℝ) ≤ ((L2149Cq i).toQ : ℝ) := by
  intro i
  have h : (L2149Lo i).toQ ≤ (L2149Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2149Hhi : ∀ i, ((L2149Cq i).toQ : ℝ) ≤ ((L2149Hi i).toQ : ℝ) := by
  intro i
  have h : (L2149Cq i).toQ ≤ (L2149Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2149Hwlo : ∀ i, ((L2149Cq i).toQ : ℝ) - ((L2149Lo i).toQ : ℝ) ≤ ((L2149Wq i).toQ : ℝ) := by
  intro i
  have h : (L2149Cq i).toQ - (L2149Lo i).toQ ≤ (L2149Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2149Hwhi : ∀ i, ((L2149Hi i).toQ : ℝ) - ((L2149Cq i).toQ : ℝ) ≤ ((L2149Wq i).toQ : ℝ) := by
  intro i
  have h : (L2149Hi i).toQ - (L2149Cq i).toQ ≤ (L2149Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2149Ctx : NLCtx L2149Cert :=
  mkCtx L2149Cert L2149Hlo L2149Hhi L2149Hwlo L2149Hwhi

/-- **The packed terminal accepts `L2149`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2149Term : pCheckTerm L2149W L2149Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2149TermPos : ∀ x ∈ L2149Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2149Ctx) L2149W_le L2149W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2149Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2149Shape pshapes_len)
    L2149Shape hpos hfoldPS L2149Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2149Bank {x : Fin 6 → ℝ} (hx : x ∈ L2149Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2149TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2150 -/

def L2150Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2150Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2150Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2150Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2150Cert : NLICert6 := mkRad2Cert L2150Lo L2150Hi L2150Cq L2150Wq

def L2150W : Fin 6 → PInt := rad2W L2150Cert

theorem L2150W_le : ∀ i, (L2150Cert.wq i).toQ ≤ (L2150W i).toQ := rad2W_le _

theorem L2150W_nonneg : ∀ i, 0 ≤ (L2150Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2150Wq i).toQ := by fin_cases i <;> norm_num [L2150Wq, QR.toQ]
  exact h

theorem L2150Shape : L2150Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2150Hlo : ∀ i, ((L2150Lo i).toQ : ℝ) ≤ ((L2150Cq i).toQ : ℝ) := by
  intro i
  have h : (L2150Lo i).toQ ≤ (L2150Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2150Hhi : ∀ i, ((L2150Cq i).toQ : ℝ) ≤ ((L2150Hi i).toQ : ℝ) := by
  intro i
  have h : (L2150Cq i).toQ ≤ (L2150Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2150Hwlo : ∀ i, ((L2150Cq i).toQ : ℝ) - ((L2150Lo i).toQ : ℝ) ≤ ((L2150Wq i).toQ : ℝ) := by
  intro i
  have h : (L2150Cq i).toQ - (L2150Lo i).toQ ≤ (L2150Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2150Hwhi : ∀ i, ((L2150Hi i).toQ : ℝ) - ((L2150Cq i).toQ : ℝ) ≤ ((L2150Wq i).toQ : ℝ) := by
  intro i
  have h : (L2150Hi i).toQ - (L2150Cq i).toQ ≤ (L2150Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2150Ctx : NLCtx L2150Cert :=
  mkCtx L2150Cert L2150Hlo L2150Hhi L2150Hwlo L2150Hwhi

/-- **The packed terminal accepts `L2150`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2150Term : pCheckTerm L2150W L2150Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2150TermPos : ∀ x ∈ L2150Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2150Ctx) L2150W_le L2150W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2150Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2150Shape pshapes_len)
    L2150Shape hpos hfoldPS L2150Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2150Bank {x : Fin 6 → ℝ} (hx : x ∈ L2150Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2150TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2151 -/

def L2151Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2151Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2151Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2151Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2151Cert : NLICert6 := mkRad2Cert L2151Lo L2151Hi L2151Cq L2151Wq

def L2151W : Fin 6 → PInt := rad2W L2151Cert

theorem L2151W_le : ∀ i, (L2151Cert.wq i).toQ ≤ (L2151W i).toQ := rad2W_le _

theorem L2151W_nonneg : ∀ i, 0 ≤ (L2151Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2151Wq i).toQ := by fin_cases i <;> norm_num [L2151Wq, QR.toQ]
  exact h

theorem L2151Shape : L2151Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2151Hlo : ∀ i, ((L2151Lo i).toQ : ℝ) ≤ ((L2151Cq i).toQ : ℝ) := by
  intro i
  have h : (L2151Lo i).toQ ≤ (L2151Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2151Hhi : ∀ i, ((L2151Cq i).toQ : ℝ) ≤ ((L2151Hi i).toQ : ℝ) := by
  intro i
  have h : (L2151Cq i).toQ ≤ (L2151Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2151Hwlo : ∀ i, ((L2151Cq i).toQ : ℝ) - ((L2151Lo i).toQ : ℝ) ≤ ((L2151Wq i).toQ : ℝ) := by
  intro i
  have h : (L2151Cq i).toQ - (L2151Lo i).toQ ≤ (L2151Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2151Hwhi : ∀ i, ((L2151Hi i).toQ : ℝ) - ((L2151Cq i).toQ : ℝ) ≤ ((L2151Wq i).toQ : ℝ) := by
  intro i
  have h : (L2151Hi i).toQ - (L2151Cq i).toQ ≤ (L2151Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2151Ctx : NLCtx L2151Cert :=
  mkCtx L2151Cert L2151Hlo L2151Hhi L2151Hwlo L2151Hwhi

/-- **The packed terminal accepts `L2151`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2151Term : pCheckTerm L2151W L2151Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2151TermPos : ∀ x ∈ L2151Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2151Ctx) L2151W_le L2151W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2151Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2151Shape pshapes_len)
    L2151Shape hpos hfoldPS L2151Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2151Bank {x : Fin 6 → ℝ} (hx : x ∈ L2151Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2151TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2152 -/

def L2152Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2152Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2152Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2152Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2152Cert : NLICert6 := mkRad2Cert L2152Lo L2152Hi L2152Cq L2152Wq

def L2152W : Fin 6 → PInt := rad2W L2152Cert

theorem L2152W_le : ∀ i, (L2152Cert.wq i).toQ ≤ (L2152W i).toQ := rad2W_le _

theorem L2152W_nonneg : ∀ i, 0 ≤ (L2152Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2152Wq i).toQ := by fin_cases i <;> norm_num [L2152Wq, QR.toQ]
  exact h

theorem L2152Shape : L2152Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2152Hlo : ∀ i, ((L2152Lo i).toQ : ℝ) ≤ ((L2152Cq i).toQ : ℝ) := by
  intro i
  have h : (L2152Lo i).toQ ≤ (L2152Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2152Hhi : ∀ i, ((L2152Cq i).toQ : ℝ) ≤ ((L2152Hi i).toQ : ℝ) := by
  intro i
  have h : (L2152Cq i).toQ ≤ (L2152Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2152Hwlo : ∀ i, ((L2152Cq i).toQ : ℝ) - ((L2152Lo i).toQ : ℝ) ≤ ((L2152Wq i).toQ : ℝ) := by
  intro i
  have h : (L2152Cq i).toQ - (L2152Lo i).toQ ≤ (L2152Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2152Hwhi : ∀ i, ((L2152Hi i).toQ : ℝ) - ((L2152Cq i).toQ : ℝ) ≤ ((L2152Wq i).toQ : ℝ) := by
  intro i
  have h : (L2152Hi i).toQ - (L2152Cq i).toQ ≤ (L2152Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2152Ctx : NLCtx L2152Cert :=
  mkCtx L2152Cert L2152Hlo L2152Hhi L2152Hwlo L2152Hwhi

/-- **The packed terminal accepts `L2152`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2152Term : pCheckTerm L2152W L2152Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2152TermPos : ∀ x ∈ L2152Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2152Ctx) L2152W_le L2152W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2152Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2152Shape pshapes_len)
    L2152Shape hpos hfoldPS L2152Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2152Bank {x : Fin 6 → ℝ} (hx : x ∈ L2152Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2152TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2153 -/

def L2153Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2153Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2153Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2153Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2153Cert : NLICert6 := mkRad2Cert L2153Lo L2153Hi L2153Cq L2153Wq

def L2153W : Fin 6 → PInt := rad2W L2153Cert

theorem L2153W_le : ∀ i, (L2153Cert.wq i).toQ ≤ (L2153W i).toQ := rad2W_le _

theorem L2153W_nonneg : ∀ i, 0 ≤ (L2153Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2153Wq i).toQ := by fin_cases i <;> norm_num [L2153Wq, QR.toQ]
  exact h

theorem L2153Shape : L2153Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2153Hlo : ∀ i, ((L2153Lo i).toQ : ℝ) ≤ ((L2153Cq i).toQ : ℝ) := by
  intro i
  have h : (L2153Lo i).toQ ≤ (L2153Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2153Hhi : ∀ i, ((L2153Cq i).toQ : ℝ) ≤ ((L2153Hi i).toQ : ℝ) := by
  intro i
  have h : (L2153Cq i).toQ ≤ (L2153Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2153Hwlo : ∀ i, ((L2153Cq i).toQ : ℝ) - ((L2153Lo i).toQ : ℝ) ≤ ((L2153Wq i).toQ : ℝ) := by
  intro i
  have h : (L2153Cq i).toQ - (L2153Lo i).toQ ≤ (L2153Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2153Hwhi : ∀ i, ((L2153Hi i).toQ : ℝ) - ((L2153Cq i).toQ : ℝ) ≤ ((L2153Wq i).toQ : ℝ) := by
  intro i
  have h : (L2153Hi i).toQ - (L2153Cq i).toQ ≤ (L2153Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2153Ctx : NLCtx L2153Cert :=
  mkCtx L2153Cert L2153Hlo L2153Hhi L2153Hwlo L2153Hwhi

/-- **The packed terminal accepts `L2153`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2153Term : pCheckTerm L2153W L2153Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2153TermPos : ∀ x ∈ L2153Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2153Ctx) L2153W_le L2153W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2153Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2153Shape pshapes_len)
    L2153Shape hpos hfoldPS L2153Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2153Bank {x : Fin 6 → ℝ} (hx : x ∈ L2153Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2153TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2154 -/

def L2154Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2154Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L2154Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2154Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2154Cert : NLICert6 := mkRad2Cert L2154Lo L2154Hi L2154Cq L2154Wq

def L2154W : Fin 6 → PInt := rad2W L2154Cert

theorem L2154W_le : ∀ i, (L2154Cert.wq i).toQ ≤ (L2154W i).toQ := rad2W_le _

theorem L2154W_nonneg : ∀ i, 0 ≤ (L2154Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2154Wq i).toQ := by fin_cases i <;> norm_num [L2154Wq, QR.toQ]
  exact h

theorem L2154Shape : L2154Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2154Hlo : ∀ i, ((L2154Lo i).toQ : ℝ) ≤ ((L2154Cq i).toQ : ℝ) := by
  intro i
  have h : (L2154Lo i).toQ ≤ (L2154Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2154Hhi : ∀ i, ((L2154Cq i).toQ : ℝ) ≤ ((L2154Hi i).toQ : ℝ) := by
  intro i
  have h : (L2154Cq i).toQ ≤ (L2154Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2154Hwlo : ∀ i, ((L2154Cq i).toQ : ℝ) - ((L2154Lo i).toQ : ℝ) ≤ ((L2154Wq i).toQ : ℝ) := by
  intro i
  have h : (L2154Cq i).toQ - (L2154Lo i).toQ ≤ (L2154Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2154Hwhi : ∀ i, ((L2154Hi i).toQ : ℝ) - ((L2154Cq i).toQ : ℝ) ≤ ((L2154Wq i).toQ : ℝ) := by
  intro i
  have h : (L2154Hi i).toQ - (L2154Cq i).toQ ≤ (L2154Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2154Ctx : NLCtx L2154Cert :=
  mkCtx L2154Cert L2154Hlo L2154Hhi L2154Hwlo L2154Hwhi

/-- **The packed terminal accepts `L2154`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2154Term : pCheckTerm L2154W L2154Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2154TermPos : ∀ x ∈ L2154Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2154Ctx) L2154W_le L2154W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2154Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2154Shape pshapes_len)
    L2154Shape hpos hfoldPS L2154Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2154Bank {x : Fin 6 → ℝ} (hx : x ∈ L2154Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2154TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2155 -/

def L2155Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2155Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2155Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2155Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2155Cert : NLICert6 := mkRad2Cert L2155Lo L2155Hi L2155Cq L2155Wq

def L2155W : Fin 6 → PInt := rad2W L2155Cert

theorem L2155W_le : ∀ i, (L2155Cert.wq i).toQ ≤ (L2155W i).toQ := rad2W_le _

theorem L2155W_nonneg : ∀ i, 0 ≤ (L2155Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2155Wq i).toQ := by fin_cases i <;> norm_num [L2155Wq, QR.toQ]
  exact h

theorem L2155Shape : L2155Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2155Hlo : ∀ i, ((L2155Lo i).toQ : ℝ) ≤ ((L2155Cq i).toQ : ℝ) := by
  intro i
  have h : (L2155Lo i).toQ ≤ (L2155Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2155Hhi : ∀ i, ((L2155Cq i).toQ : ℝ) ≤ ((L2155Hi i).toQ : ℝ) := by
  intro i
  have h : (L2155Cq i).toQ ≤ (L2155Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2155Hwlo : ∀ i, ((L2155Cq i).toQ : ℝ) - ((L2155Lo i).toQ : ℝ) ≤ ((L2155Wq i).toQ : ℝ) := by
  intro i
  have h : (L2155Cq i).toQ - (L2155Lo i).toQ ≤ (L2155Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2155Hwhi : ∀ i, ((L2155Hi i).toQ : ℝ) - ((L2155Cq i).toQ : ℝ) ≤ ((L2155Wq i).toQ : ℝ) := by
  intro i
  have h : (L2155Hi i).toQ - (L2155Cq i).toQ ≤ (L2155Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2155Ctx : NLCtx L2155Cert :=
  mkCtx L2155Cert L2155Hlo L2155Hhi L2155Hwlo L2155Hwhi

/-- **The packed terminal accepts `L2155`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2155Term : pCheckTerm L2155W L2155Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2155TermPos : ∀ x ∈ L2155Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2155Ctx) L2155W_le L2155W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2155Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2155Shape pshapes_len)
    L2155Shape hpos hfoldPS L2155Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2155Bank {x : Fin 6 → ℝ} (hx : x ∈ L2155Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2155TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2156 -/

def L2156Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2156Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2156Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2156Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2156Cert : NLICert6 := mkRad2Cert L2156Lo L2156Hi L2156Cq L2156Wq

def L2156W : Fin 6 → PInt := rad2W L2156Cert

theorem L2156W_le : ∀ i, (L2156Cert.wq i).toQ ≤ (L2156W i).toQ := rad2W_le _

theorem L2156W_nonneg : ∀ i, 0 ≤ (L2156Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2156Wq i).toQ := by fin_cases i <;> norm_num [L2156Wq, QR.toQ]
  exact h

theorem L2156Shape : L2156Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2156Hlo : ∀ i, ((L2156Lo i).toQ : ℝ) ≤ ((L2156Cq i).toQ : ℝ) := by
  intro i
  have h : (L2156Lo i).toQ ≤ (L2156Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2156Hhi : ∀ i, ((L2156Cq i).toQ : ℝ) ≤ ((L2156Hi i).toQ : ℝ) := by
  intro i
  have h : (L2156Cq i).toQ ≤ (L2156Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2156Hwlo : ∀ i, ((L2156Cq i).toQ : ℝ) - ((L2156Lo i).toQ : ℝ) ≤ ((L2156Wq i).toQ : ℝ) := by
  intro i
  have h : (L2156Cq i).toQ - (L2156Lo i).toQ ≤ (L2156Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2156Hwhi : ∀ i, ((L2156Hi i).toQ : ℝ) - ((L2156Cq i).toQ : ℝ) ≤ ((L2156Wq i).toQ : ℝ) := by
  intro i
  have h : (L2156Hi i).toQ - (L2156Cq i).toQ ≤ (L2156Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2156Ctx : NLCtx L2156Cert :=
  mkCtx L2156Cert L2156Hlo L2156Hhi L2156Hwlo L2156Hwhi

/-- **The packed terminal accepts `L2156`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2156Term : pCheckTerm L2156W L2156Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2156TermPos : ∀ x ∈ L2156Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2156Ctx) L2156W_le L2156W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2156Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2156Shape pshapes_len)
    L2156Shape hpos hfoldPS L2156Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2156Bank {x : Fin 6 → ℝ} (hx : x ∈ L2156Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2156TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2157 -/

def L2157Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2157Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2157Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2157Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2157Cert : NLICert6 := mkRad2Cert L2157Lo L2157Hi L2157Cq L2157Wq

def L2157W : Fin 6 → PInt := rad2W L2157Cert

theorem L2157W_le : ∀ i, (L2157Cert.wq i).toQ ≤ (L2157W i).toQ := rad2W_le _

theorem L2157W_nonneg : ∀ i, 0 ≤ (L2157Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2157Wq i).toQ := by fin_cases i <;> norm_num [L2157Wq, QR.toQ]
  exact h

theorem L2157Shape : L2157Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2157Hlo : ∀ i, ((L2157Lo i).toQ : ℝ) ≤ ((L2157Cq i).toQ : ℝ) := by
  intro i
  have h : (L2157Lo i).toQ ≤ (L2157Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2157Hhi : ∀ i, ((L2157Cq i).toQ : ℝ) ≤ ((L2157Hi i).toQ : ℝ) := by
  intro i
  have h : (L2157Cq i).toQ ≤ (L2157Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2157Hwlo : ∀ i, ((L2157Cq i).toQ : ℝ) - ((L2157Lo i).toQ : ℝ) ≤ ((L2157Wq i).toQ : ℝ) := by
  intro i
  have h : (L2157Cq i).toQ - (L2157Lo i).toQ ≤ (L2157Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2157Hwhi : ∀ i, ((L2157Hi i).toQ : ℝ) - ((L2157Cq i).toQ : ℝ) ≤ ((L2157Wq i).toQ : ℝ) := by
  intro i
  have h : (L2157Hi i).toQ - (L2157Cq i).toQ ≤ (L2157Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2157Ctx : NLCtx L2157Cert :=
  mkCtx L2157Cert L2157Hlo L2157Hhi L2157Hwlo L2157Hwhi

/-- **The packed terminal accepts `L2157`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2157Term : pCheckTerm L2157W L2157Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2157TermPos : ∀ x ∈ L2157Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2157Ctx) L2157W_le L2157W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2157Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2157Shape pshapes_len)
    L2157Shape hpos hfoldPS L2157Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2157Bank {x : Fin 6 → ℝ} (hx : x ∈ L2157Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2157TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2158 -/

def L2158Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2158Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2158Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2158Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2158Cert : NLICert6 := mkRad2Cert L2158Lo L2158Hi L2158Cq L2158Wq

def L2158W : Fin 6 → PInt := rad2W L2158Cert

theorem L2158W_le : ∀ i, (L2158Cert.wq i).toQ ≤ (L2158W i).toQ := rad2W_le _

theorem L2158W_nonneg : ∀ i, 0 ≤ (L2158Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2158Wq i).toQ := by fin_cases i <;> norm_num [L2158Wq, QR.toQ]
  exact h

theorem L2158Shape : L2158Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2158Hlo : ∀ i, ((L2158Lo i).toQ : ℝ) ≤ ((L2158Cq i).toQ : ℝ) := by
  intro i
  have h : (L2158Lo i).toQ ≤ (L2158Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2158Hhi : ∀ i, ((L2158Cq i).toQ : ℝ) ≤ ((L2158Hi i).toQ : ℝ) := by
  intro i
  have h : (L2158Cq i).toQ ≤ (L2158Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2158Hwlo : ∀ i, ((L2158Cq i).toQ : ℝ) - ((L2158Lo i).toQ : ℝ) ≤ ((L2158Wq i).toQ : ℝ) := by
  intro i
  have h : (L2158Cq i).toQ - (L2158Lo i).toQ ≤ (L2158Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2158Hwhi : ∀ i, ((L2158Hi i).toQ : ℝ) - ((L2158Cq i).toQ : ℝ) ≤ ((L2158Wq i).toQ : ℝ) := by
  intro i
  have h : (L2158Hi i).toQ - (L2158Cq i).toQ ≤ (L2158Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2158Ctx : NLCtx L2158Cert :=
  mkCtx L2158Cert L2158Hlo L2158Hhi L2158Hwlo L2158Hwhi

/-- **The packed terminal accepts `L2158`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2158Term : pCheckTerm L2158W L2158Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2158TermPos : ∀ x ∈ L2158Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2158Ctx) L2158W_le L2158W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2158Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2158Shape pshapes_len)
    L2158Shape hpos hfoldPS L2158Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2158Bank {x : Fin 6 → ℝ} (hx : x ∈ L2158Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2158TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2159 -/

def L2159Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2159Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2159Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2159Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2159Cert : NLICert6 := mkRad2Cert L2159Lo L2159Hi L2159Cq L2159Wq

def L2159W : Fin 6 → PInt := rad2W L2159Cert

theorem L2159W_le : ∀ i, (L2159Cert.wq i).toQ ≤ (L2159W i).toQ := rad2W_le _

theorem L2159W_nonneg : ∀ i, 0 ≤ (L2159Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2159Wq i).toQ := by fin_cases i <;> norm_num [L2159Wq, QR.toQ]
  exact h

theorem L2159Shape : L2159Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2159Hlo : ∀ i, ((L2159Lo i).toQ : ℝ) ≤ ((L2159Cq i).toQ : ℝ) := by
  intro i
  have h : (L2159Lo i).toQ ≤ (L2159Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2159Hhi : ∀ i, ((L2159Cq i).toQ : ℝ) ≤ ((L2159Hi i).toQ : ℝ) := by
  intro i
  have h : (L2159Cq i).toQ ≤ (L2159Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2159Hwlo : ∀ i, ((L2159Cq i).toQ : ℝ) - ((L2159Lo i).toQ : ℝ) ≤ ((L2159Wq i).toQ : ℝ) := by
  intro i
  have h : (L2159Cq i).toQ - (L2159Lo i).toQ ≤ (L2159Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2159Hwhi : ∀ i, ((L2159Hi i).toQ : ℝ) - ((L2159Cq i).toQ : ℝ) ≤ ((L2159Wq i).toQ : ℝ) := by
  intro i
  have h : (L2159Hi i).toQ - (L2159Cq i).toQ ≤ (L2159Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2159Ctx : NLCtx L2159Cert :=
  mkCtx L2159Cert L2159Hlo L2159Hhi L2159Hwlo L2159Hwhi

/-- **The packed terminal accepts `L2159`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2159Term : pCheckTerm L2159W L2159Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2159TermPos : ∀ x ∈ L2159Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2159Ctx) L2159W_le L2159W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2159Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2159Shape pshapes_len)
    L2159Shape hpos hfoldPS L2159Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2159Bank {x : Fin 6 → ℝ} (hx : x ∈ L2159Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2159TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
