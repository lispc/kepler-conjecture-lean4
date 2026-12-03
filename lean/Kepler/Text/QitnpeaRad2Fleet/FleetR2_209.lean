/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_209 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3344 -/

def L3344Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3344Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3344Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3344Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3344Cert : NLICert6 := mkRad2Cert L3344Lo L3344Hi L3344Cq L3344Wq

def L3344W : Fin 6 → PInt := rad2W L3344Cert

theorem L3344W_le : ∀ i, (L3344Cert.wq i).toQ ≤ (L3344W i).toQ := rad2W_le _

theorem L3344W_nonneg : ∀ i, 0 ≤ (L3344Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3344Wq i).toQ := by fin_cases i <;> norm_num [L3344Wq, QR.toQ]
  exact h

theorem L3344Shape : L3344Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3344Hlo : ∀ i, ((L3344Lo i).toQ : ℝ) ≤ ((L3344Cq i).toQ : ℝ) := by
  intro i
  have h : (L3344Lo i).toQ ≤ (L3344Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3344Hhi : ∀ i, ((L3344Cq i).toQ : ℝ) ≤ ((L3344Hi i).toQ : ℝ) := by
  intro i
  have h : (L3344Cq i).toQ ≤ (L3344Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3344Hwlo : ∀ i, ((L3344Cq i).toQ : ℝ) - ((L3344Lo i).toQ : ℝ) ≤ ((L3344Wq i).toQ : ℝ) := by
  intro i
  have h : (L3344Cq i).toQ - (L3344Lo i).toQ ≤ (L3344Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3344Hwhi : ∀ i, ((L3344Hi i).toQ : ℝ) - ((L3344Cq i).toQ : ℝ) ≤ ((L3344Wq i).toQ : ℝ) := by
  intro i
  have h : (L3344Hi i).toQ - (L3344Cq i).toQ ≤ (L3344Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3344Ctx : NLCtx L3344Cert :=
  mkCtx L3344Cert L3344Hlo L3344Hhi L3344Hwlo L3344Hwhi

/-- **The packed terminal accepts `L3344`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3344Term : pCheckTerm L3344W L3344Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3344TermPos : ∀ x ∈ L3344Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3344Ctx) L3344W_le L3344W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3344Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3344Shape pshapes_len)
    L3344Shape hpos hfoldPS L3344Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3344Bank {x : Fin 6 → ℝ} (hx : x ∈ L3344Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3344TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3345 -/

def L3345Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3345Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3345Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3345Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3345Cert : NLICert6 := mkRad2Cert L3345Lo L3345Hi L3345Cq L3345Wq

def L3345W : Fin 6 → PInt := rad2W L3345Cert

theorem L3345W_le : ∀ i, (L3345Cert.wq i).toQ ≤ (L3345W i).toQ := rad2W_le _

theorem L3345W_nonneg : ∀ i, 0 ≤ (L3345Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3345Wq i).toQ := by fin_cases i <;> norm_num [L3345Wq, QR.toQ]
  exact h

theorem L3345Shape : L3345Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3345Hlo : ∀ i, ((L3345Lo i).toQ : ℝ) ≤ ((L3345Cq i).toQ : ℝ) := by
  intro i
  have h : (L3345Lo i).toQ ≤ (L3345Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3345Hhi : ∀ i, ((L3345Cq i).toQ : ℝ) ≤ ((L3345Hi i).toQ : ℝ) := by
  intro i
  have h : (L3345Cq i).toQ ≤ (L3345Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3345Hwlo : ∀ i, ((L3345Cq i).toQ : ℝ) - ((L3345Lo i).toQ : ℝ) ≤ ((L3345Wq i).toQ : ℝ) := by
  intro i
  have h : (L3345Cq i).toQ - (L3345Lo i).toQ ≤ (L3345Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3345Hwhi : ∀ i, ((L3345Hi i).toQ : ℝ) - ((L3345Cq i).toQ : ℝ) ≤ ((L3345Wq i).toQ : ℝ) := by
  intro i
  have h : (L3345Hi i).toQ - (L3345Cq i).toQ ≤ (L3345Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3345Ctx : NLCtx L3345Cert :=
  mkCtx L3345Cert L3345Hlo L3345Hhi L3345Hwlo L3345Hwhi

/-- **The packed terminal accepts `L3345`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3345Term : pCheckTerm L3345W L3345Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3345TermPos : ∀ x ∈ L3345Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3345Ctx) L3345W_le L3345W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3345Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3345Shape pshapes_len)
    L3345Shape hpos hfoldPS L3345Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3345Bank {x : Fin 6 → ℝ} (hx : x ∈ L3345Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3345TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3346 -/

def L3346Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3346Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3346Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3346Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3346Cert : NLICert6 := mkRad2Cert L3346Lo L3346Hi L3346Cq L3346Wq

def L3346W : Fin 6 → PInt := rad2W L3346Cert

theorem L3346W_le : ∀ i, (L3346Cert.wq i).toQ ≤ (L3346W i).toQ := rad2W_le _

theorem L3346W_nonneg : ∀ i, 0 ≤ (L3346Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3346Wq i).toQ := by fin_cases i <;> norm_num [L3346Wq, QR.toQ]
  exact h

theorem L3346Shape : L3346Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3346Hlo : ∀ i, ((L3346Lo i).toQ : ℝ) ≤ ((L3346Cq i).toQ : ℝ) := by
  intro i
  have h : (L3346Lo i).toQ ≤ (L3346Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3346Hhi : ∀ i, ((L3346Cq i).toQ : ℝ) ≤ ((L3346Hi i).toQ : ℝ) := by
  intro i
  have h : (L3346Cq i).toQ ≤ (L3346Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3346Hwlo : ∀ i, ((L3346Cq i).toQ : ℝ) - ((L3346Lo i).toQ : ℝ) ≤ ((L3346Wq i).toQ : ℝ) := by
  intro i
  have h : (L3346Cq i).toQ - (L3346Lo i).toQ ≤ (L3346Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3346Hwhi : ∀ i, ((L3346Hi i).toQ : ℝ) - ((L3346Cq i).toQ : ℝ) ≤ ((L3346Wq i).toQ : ℝ) := by
  intro i
  have h : (L3346Hi i).toQ - (L3346Cq i).toQ ≤ (L3346Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3346Ctx : NLCtx L3346Cert :=
  mkCtx L3346Cert L3346Hlo L3346Hhi L3346Hwlo L3346Hwhi

/-- **The packed terminal accepts `L3346`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3346Term : pCheckTerm L3346W L3346Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3346TermPos : ∀ x ∈ L3346Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3346Ctx) L3346W_le L3346W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3346Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3346Shape pshapes_len)
    L3346Shape hpos hfoldPS L3346Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3346Bank {x : Fin 6 → ℝ} (hx : x ∈ L3346Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3346TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3347 -/

def L3347Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3347Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3347Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3347Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3347Cert : NLICert6 := mkRad2Cert L3347Lo L3347Hi L3347Cq L3347Wq

def L3347W : Fin 6 → PInt := rad2W L3347Cert

theorem L3347W_le : ∀ i, (L3347Cert.wq i).toQ ≤ (L3347W i).toQ := rad2W_le _

theorem L3347W_nonneg : ∀ i, 0 ≤ (L3347Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3347Wq i).toQ := by fin_cases i <;> norm_num [L3347Wq, QR.toQ]
  exact h

theorem L3347Shape : L3347Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3347Hlo : ∀ i, ((L3347Lo i).toQ : ℝ) ≤ ((L3347Cq i).toQ : ℝ) := by
  intro i
  have h : (L3347Lo i).toQ ≤ (L3347Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3347Hhi : ∀ i, ((L3347Cq i).toQ : ℝ) ≤ ((L3347Hi i).toQ : ℝ) := by
  intro i
  have h : (L3347Cq i).toQ ≤ (L3347Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3347Hwlo : ∀ i, ((L3347Cq i).toQ : ℝ) - ((L3347Lo i).toQ : ℝ) ≤ ((L3347Wq i).toQ : ℝ) := by
  intro i
  have h : (L3347Cq i).toQ - (L3347Lo i).toQ ≤ (L3347Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3347Hwhi : ∀ i, ((L3347Hi i).toQ : ℝ) - ((L3347Cq i).toQ : ℝ) ≤ ((L3347Wq i).toQ : ℝ) := by
  intro i
  have h : (L3347Hi i).toQ - (L3347Cq i).toQ ≤ (L3347Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3347Ctx : NLCtx L3347Cert :=
  mkCtx L3347Cert L3347Hlo L3347Hhi L3347Hwlo L3347Hwhi

/-- **The packed terminal accepts `L3347`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3347Term : pCheckTerm L3347W L3347Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3347TermPos : ∀ x ∈ L3347Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3347Ctx) L3347W_le L3347W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3347Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3347Shape pshapes_len)
    L3347Shape hpos hfoldPS L3347Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3347Bank {x : Fin 6 → ℝ} (hx : x ∈ L3347Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3347TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3348 -/

def L3348Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3348Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3348Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3348Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3348Cert : NLICert6 := mkRad2Cert L3348Lo L3348Hi L3348Cq L3348Wq

def L3348W : Fin 6 → PInt := rad2W L3348Cert

theorem L3348W_le : ∀ i, (L3348Cert.wq i).toQ ≤ (L3348W i).toQ := rad2W_le _

theorem L3348W_nonneg : ∀ i, 0 ≤ (L3348Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3348Wq i).toQ := by fin_cases i <;> norm_num [L3348Wq, QR.toQ]
  exact h

theorem L3348Shape : L3348Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3348Hlo : ∀ i, ((L3348Lo i).toQ : ℝ) ≤ ((L3348Cq i).toQ : ℝ) := by
  intro i
  have h : (L3348Lo i).toQ ≤ (L3348Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3348Hhi : ∀ i, ((L3348Cq i).toQ : ℝ) ≤ ((L3348Hi i).toQ : ℝ) := by
  intro i
  have h : (L3348Cq i).toQ ≤ (L3348Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3348Hwlo : ∀ i, ((L3348Cq i).toQ : ℝ) - ((L3348Lo i).toQ : ℝ) ≤ ((L3348Wq i).toQ : ℝ) := by
  intro i
  have h : (L3348Cq i).toQ - (L3348Lo i).toQ ≤ (L3348Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3348Hwhi : ∀ i, ((L3348Hi i).toQ : ℝ) - ((L3348Cq i).toQ : ℝ) ≤ ((L3348Wq i).toQ : ℝ) := by
  intro i
  have h : (L3348Hi i).toQ - (L3348Cq i).toQ ≤ (L3348Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3348Ctx : NLCtx L3348Cert :=
  mkCtx L3348Cert L3348Hlo L3348Hhi L3348Hwlo L3348Hwhi

/-- **The packed terminal accepts `L3348`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3348Term : pCheckTerm L3348W L3348Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3348TermPos : ∀ x ∈ L3348Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3348Ctx) L3348W_le L3348W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3348Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3348Shape pshapes_len)
    L3348Shape hpos hfoldPS L3348Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3348Bank {x : Fin 6 → ℝ} (hx : x ∈ L3348Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3348TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3349 -/

def L3349Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3349Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3349Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3349Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3349Cert : NLICert6 := mkRad2Cert L3349Lo L3349Hi L3349Cq L3349Wq

def L3349W : Fin 6 → PInt := rad2W L3349Cert

theorem L3349W_le : ∀ i, (L3349Cert.wq i).toQ ≤ (L3349W i).toQ := rad2W_le _

theorem L3349W_nonneg : ∀ i, 0 ≤ (L3349Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3349Wq i).toQ := by fin_cases i <;> norm_num [L3349Wq, QR.toQ]
  exact h

theorem L3349Shape : L3349Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3349Hlo : ∀ i, ((L3349Lo i).toQ : ℝ) ≤ ((L3349Cq i).toQ : ℝ) := by
  intro i
  have h : (L3349Lo i).toQ ≤ (L3349Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3349Hhi : ∀ i, ((L3349Cq i).toQ : ℝ) ≤ ((L3349Hi i).toQ : ℝ) := by
  intro i
  have h : (L3349Cq i).toQ ≤ (L3349Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3349Hwlo : ∀ i, ((L3349Cq i).toQ : ℝ) - ((L3349Lo i).toQ : ℝ) ≤ ((L3349Wq i).toQ : ℝ) := by
  intro i
  have h : (L3349Cq i).toQ - (L3349Lo i).toQ ≤ (L3349Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3349Hwhi : ∀ i, ((L3349Hi i).toQ : ℝ) - ((L3349Cq i).toQ : ℝ) ≤ ((L3349Wq i).toQ : ℝ) := by
  intro i
  have h : (L3349Hi i).toQ - (L3349Cq i).toQ ≤ (L3349Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3349Ctx : NLCtx L3349Cert :=
  mkCtx L3349Cert L3349Hlo L3349Hhi L3349Hwlo L3349Hwhi

/-- **The packed terminal accepts `L3349`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3349Term : pCheckTerm L3349W L3349Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3349TermPos : ∀ x ∈ L3349Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3349Ctx) L3349W_le L3349W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3349Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3349Shape pshapes_len)
    L3349Shape hpos hfoldPS L3349Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3349Bank {x : Fin 6 → ℝ} (hx : x ∈ L3349Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3349TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3350 -/

def L3350Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3350Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3350Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3350Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3350Cert : NLICert6 := mkRad2Cert L3350Lo L3350Hi L3350Cq L3350Wq

def L3350W : Fin 6 → PInt := rad2W L3350Cert

theorem L3350W_le : ∀ i, (L3350Cert.wq i).toQ ≤ (L3350W i).toQ := rad2W_le _

theorem L3350W_nonneg : ∀ i, 0 ≤ (L3350Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3350Wq i).toQ := by fin_cases i <;> norm_num [L3350Wq, QR.toQ]
  exact h

theorem L3350Shape : L3350Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3350Hlo : ∀ i, ((L3350Lo i).toQ : ℝ) ≤ ((L3350Cq i).toQ : ℝ) := by
  intro i
  have h : (L3350Lo i).toQ ≤ (L3350Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3350Hhi : ∀ i, ((L3350Cq i).toQ : ℝ) ≤ ((L3350Hi i).toQ : ℝ) := by
  intro i
  have h : (L3350Cq i).toQ ≤ (L3350Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3350Hwlo : ∀ i, ((L3350Cq i).toQ : ℝ) - ((L3350Lo i).toQ : ℝ) ≤ ((L3350Wq i).toQ : ℝ) := by
  intro i
  have h : (L3350Cq i).toQ - (L3350Lo i).toQ ≤ (L3350Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3350Hwhi : ∀ i, ((L3350Hi i).toQ : ℝ) - ((L3350Cq i).toQ : ℝ) ≤ ((L3350Wq i).toQ : ℝ) := by
  intro i
  have h : (L3350Hi i).toQ - (L3350Cq i).toQ ≤ (L3350Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3350Ctx : NLCtx L3350Cert :=
  mkCtx L3350Cert L3350Hlo L3350Hhi L3350Hwlo L3350Hwhi

/-- **The packed terminal accepts `L3350`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3350Term : pCheckTerm L3350W L3350Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3350TermPos : ∀ x ∈ L3350Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3350Ctx) L3350W_le L3350W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3350Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3350Shape pshapes_len)
    L3350Shape hpos hfoldPS L3350Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3350Bank {x : Fin 6 → ℝ} (hx : x ∈ L3350Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3350TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3351 -/

def L3351Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3351Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3351Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3351Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3351Cert : NLICert6 := mkRad2Cert L3351Lo L3351Hi L3351Cq L3351Wq

def L3351W : Fin 6 → PInt := rad2W L3351Cert

theorem L3351W_le : ∀ i, (L3351Cert.wq i).toQ ≤ (L3351W i).toQ := rad2W_le _

theorem L3351W_nonneg : ∀ i, 0 ≤ (L3351Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3351Wq i).toQ := by fin_cases i <;> norm_num [L3351Wq, QR.toQ]
  exact h

theorem L3351Shape : L3351Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3351Hlo : ∀ i, ((L3351Lo i).toQ : ℝ) ≤ ((L3351Cq i).toQ : ℝ) := by
  intro i
  have h : (L3351Lo i).toQ ≤ (L3351Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3351Hhi : ∀ i, ((L3351Cq i).toQ : ℝ) ≤ ((L3351Hi i).toQ : ℝ) := by
  intro i
  have h : (L3351Cq i).toQ ≤ (L3351Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3351Hwlo : ∀ i, ((L3351Cq i).toQ : ℝ) - ((L3351Lo i).toQ : ℝ) ≤ ((L3351Wq i).toQ : ℝ) := by
  intro i
  have h : (L3351Cq i).toQ - (L3351Lo i).toQ ≤ (L3351Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3351Hwhi : ∀ i, ((L3351Hi i).toQ : ℝ) - ((L3351Cq i).toQ : ℝ) ≤ ((L3351Wq i).toQ : ℝ) := by
  intro i
  have h : (L3351Hi i).toQ - (L3351Cq i).toQ ≤ (L3351Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3351Ctx : NLCtx L3351Cert :=
  mkCtx L3351Cert L3351Hlo L3351Hhi L3351Hwlo L3351Hwhi

/-- **The packed terminal accepts `L3351`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3351Term : pCheckTerm L3351W L3351Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3351TermPos : ∀ x ∈ L3351Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3351Ctx) L3351W_le L3351W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3351Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3351Shape pshapes_len)
    L3351Shape hpos hfoldPS L3351Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3351Bank {x : Fin 6 → ℝ} (hx : x ∈ L3351Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3351TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3352 -/

def L3352Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3352Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3352Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3352Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3352Cert : NLICert6 := mkRad2Cert L3352Lo L3352Hi L3352Cq L3352Wq

def L3352W : Fin 6 → PInt := rad2W L3352Cert

theorem L3352W_le : ∀ i, (L3352Cert.wq i).toQ ≤ (L3352W i).toQ := rad2W_le _

theorem L3352W_nonneg : ∀ i, 0 ≤ (L3352Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3352Wq i).toQ := by fin_cases i <;> norm_num [L3352Wq, QR.toQ]
  exact h

theorem L3352Shape : L3352Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3352Hlo : ∀ i, ((L3352Lo i).toQ : ℝ) ≤ ((L3352Cq i).toQ : ℝ) := by
  intro i
  have h : (L3352Lo i).toQ ≤ (L3352Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3352Hhi : ∀ i, ((L3352Cq i).toQ : ℝ) ≤ ((L3352Hi i).toQ : ℝ) := by
  intro i
  have h : (L3352Cq i).toQ ≤ (L3352Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3352Hwlo : ∀ i, ((L3352Cq i).toQ : ℝ) - ((L3352Lo i).toQ : ℝ) ≤ ((L3352Wq i).toQ : ℝ) := by
  intro i
  have h : (L3352Cq i).toQ - (L3352Lo i).toQ ≤ (L3352Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3352Hwhi : ∀ i, ((L3352Hi i).toQ : ℝ) - ((L3352Cq i).toQ : ℝ) ≤ ((L3352Wq i).toQ : ℝ) := by
  intro i
  have h : (L3352Hi i).toQ - (L3352Cq i).toQ ≤ (L3352Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3352Ctx : NLCtx L3352Cert :=
  mkCtx L3352Cert L3352Hlo L3352Hhi L3352Hwlo L3352Hwhi

/-- **The packed terminal accepts `L3352`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3352Term : pCheckTerm L3352W L3352Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3352TermPos : ∀ x ∈ L3352Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3352Ctx) L3352W_le L3352W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3352Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3352Shape pshapes_len)
    L3352Shape hpos hfoldPS L3352Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3352Bank {x : Fin 6 → ℝ} (hx : x ∈ L3352Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3352TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3353 -/

def L3353Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3353Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3353Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3353Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3353Cert : NLICert6 := mkRad2Cert L3353Lo L3353Hi L3353Cq L3353Wq

def L3353W : Fin 6 → PInt := rad2W L3353Cert

theorem L3353W_le : ∀ i, (L3353Cert.wq i).toQ ≤ (L3353W i).toQ := rad2W_le _

theorem L3353W_nonneg : ∀ i, 0 ≤ (L3353Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3353Wq i).toQ := by fin_cases i <;> norm_num [L3353Wq, QR.toQ]
  exact h

theorem L3353Shape : L3353Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3353Hlo : ∀ i, ((L3353Lo i).toQ : ℝ) ≤ ((L3353Cq i).toQ : ℝ) := by
  intro i
  have h : (L3353Lo i).toQ ≤ (L3353Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3353Hhi : ∀ i, ((L3353Cq i).toQ : ℝ) ≤ ((L3353Hi i).toQ : ℝ) := by
  intro i
  have h : (L3353Cq i).toQ ≤ (L3353Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3353Hwlo : ∀ i, ((L3353Cq i).toQ : ℝ) - ((L3353Lo i).toQ : ℝ) ≤ ((L3353Wq i).toQ : ℝ) := by
  intro i
  have h : (L3353Cq i).toQ - (L3353Lo i).toQ ≤ (L3353Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3353Hwhi : ∀ i, ((L3353Hi i).toQ : ℝ) - ((L3353Cq i).toQ : ℝ) ≤ ((L3353Wq i).toQ : ℝ) := by
  intro i
  have h : (L3353Hi i).toQ - (L3353Cq i).toQ ≤ (L3353Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3353Ctx : NLCtx L3353Cert :=
  mkCtx L3353Cert L3353Hlo L3353Hhi L3353Hwlo L3353Hwhi

/-- **The packed terminal accepts `L3353`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3353Term : pCheckTerm L3353W L3353Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3353TermPos : ∀ x ∈ L3353Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3353Ctx) L3353W_le L3353W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3353Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3353Shape pshapes_len)
    L3353Shape hpos hfoldPS L3353Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3353Bank {x : Fin 6 → ℝ} (hx : x ∈ L3353Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3353TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3354 -/

def L3354Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3354Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3354Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3354Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3354Cert : NLICert6 := mkRad2Cert L3354Lo L3354Hi L3354Cq L3354Wq

def L3354W : Fin 6 → PInt := rad2W L3354Cert

theorem L3354W_le : ∀ i, (L3354Cert.wq i).toQ ≤ (L3354W i).toQ := rad2W_le _

theorem L3354W_nonneg : ∀ i, 0 ≤ (L3354Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3354Wq i).toQ := by fin_cases i <;> norm_num [L3354Wq, QR.toQ]
  exact h

theorem L3354Shape : L3354Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3354Hlo : ∀ i, ((L3354Lo i).toQ : ℝ) ≤ ((L3354Cq i).toQ : ℝ) := by
  intro i
  have h : (L3354Lo i).toQ ≤ (L3354Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3354Hhi : ∀ i, ((L3354Cq i).toQ : ℝ) ≤ ((L3354Hi i).toQ : ℝ) := by
  intro i
  have h : (L3354Cq i).toQ ≤ (L3354Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3354Hwlo : ∀ i, ((L3354Cq i).toQ : ℝ) - ((L3354Lo i).toQ : ℝ) ≤ ((L3354Wq i).toQ : ℝ) := by
  intro i
  have h : (L3354Cq i).toQ - (L3354Lo i).toQ ≤ (L3354Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3354Hwhi : ∀ i, ((L3354Hi i).toQ : ℝ) - ((L3354Cq i).toQ : ℝ) ≤ ((L3354Wq i).toQ : ℝ) := by
  intro i
  have h : (L3354Hi i).toQ - (L3354Cq i).toQ ≤ (L3354Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3354Ctx : NLCtx L3354Cert :=
  mkCtx L3354Cert L3354Hlo L3354Hhi L3354Hwlo L3354Hwhi

/-- **The packed terminal accepts `L3354`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3354Term : pCheckTerm L3354W L3354Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3354TermPos : ∀ x ∈ L3354Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3354Ctx) L3354W_le L3354W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3354Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3354Shape pshapes_len)
    L3354Shape hpos hfoldPS L3354Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3354Bank {x : Fin 6 → ℝ} (hx : x ∈ L3354Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3354TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3355 -/

def L3355Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3355Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3355Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3355Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3355Cert : NLICert6 := mkRad2Cert L3355Lo L3355Hi L3355Cq L3355Wq

def L3355W : Fin 6 → PInt := rad2W L3355Cert

theorem L3355W_le : ∀ i, (L3355Cert.wq i).toQ ≤ (L3355W i).toQ := rad2W_le _

theorem L3355W_nonneg : ∀ i, 0 ≤ (L3355Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3355Wq i).toQ := by fin_cases i <;> norm_num [L3355Wq, QR.toQ]
  exact h

theorem L3355Shape : L3355Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3355Hlo : ∀ i, ((L3355Lo i).toQ : ℝ) ≤ ((L3355Cq i).toQ : ℝ) := by
  intro i
  have h : (L3355Lo i).toQ ≤ (L3355Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3355Hhi : ∀ i, ((L3355Cq i).toQ : ℝ) ≤ ((L3355Hi i).toQ : ℝ) := by
  intro i
  have h : (L3355Cq i).toQ ≤ (L3355Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3355Hwlo : ∀ i, ((L3355Cq i).toQ : ℝ) - ((L3355Lo i).toQ : ℝ) ≤ ((L3355Wq i).toQ : ℝ) := by
  intro i
  have h : (L3355Cq i).toQ - (L3355Lo i).toQ ≤ (L3355Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3355Hwhi : ∀ i, ((L3355Hi i).toQ : ℝ) - ((L3355Cq i).toQ : ℝ) ≤ ((L3355Wq i).toQ : ℝ) := by
  intro i
  have h : (L3355Hi i).toQ - (L3355Cq i).toQ ≤ (L3355Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3355Ctx : NLCtx L3355Cert :=
  mkCtx L3355Cert L3355Hlo L3355Hhi L3355Hwlo L3355Hwhi

/-- **The packed terminal accepts `L3355`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3355Term : pCheckTerm L3355W L3355Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3355TermPos : ∀ x ∈ L3355Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3355Ctx) L3355W_le L3355W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3355Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3355Shape pshapes_len)
    L3355Shape hpos hfoldPS L3355Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3355Bank {x : Fin 6 → ℝ} (hx : x ∈ L3355Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3355TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3356 -/

def L3356Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3356Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3356Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3356Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3356Cert : NLICert6 := mkRad2Cert L3356Lo L3356Hi L3356Cq L3356Wq

def L3356W : Fin 6 → PInt := rad2W L3356Cert

theorem L3356W_le : ∀ i, (L3356Cert.wq i).toQ ≤ (L3356W i).toQ := rad2W_le _

theorem L3356W_nonneg : ∀ i, 0 ≤ (L3356Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3356Wq i).toQ := by fin_cases i <;> norm_num [L3356Wq, QR.toQ]
  exact h

theorem L3356Shape : L3356Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3356Hlo : ∀ i, ((L3356Lo i).toQ : ℝ) ≤ ((L3356Cq i).toQ : ℝ) := by
  intro i
  have h : (L3356Lo i).toQ ≤ (L3356Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3356Hhi : ∀ i, ((L3356Cq i).toQ : ℝ) ≤ ((L3356Hi i).toQ : ℝ) := by
  intro i
  have h : (L3356Cq i).toQ ≤ (L3356Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3356Hwlo : ∀ i, ((L3356Cq i).toQ : ℝ) - ((L3356Lo i).toQ : ℝ) ≤ ((L3356Wq i).toQ : ℝ) := by
  intro i
  have h : (L3356Cq i).toQ - (L3356Lo i).toQ ≤ (L3356Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3356Hwhi : ∀ i, ((L3356Hi i).toQ : ℝ) - ((L3356Cq i).toQ : ℝ) ≤ ((L3356Wq i).toQ : ℝ) := by
  intro i
  have h : (L3356Hi i).toQ - (L3356Cq i).toQ ≤ (L3356Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3356Ctx : NLCtx L3356Cert :=
  mkCtx L3356Cert L3356Hlo L3356Hhi L3356Hwlo L3356Hwhi

/-- **The packed terminal accepts `L3356`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3356Term : pCheckTerm L3356W L3356Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3356TermPos : ∀ x ∈ L3356Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3356Ctx) L3356W_le L3356W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3356Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3356Shape pshapes_len)
    L3356Shape hpos hfoldPS L3356Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3356Bank {x : Fin 6 → ℝ} (hx : x ∈ L3356Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3356TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3357 -/

def L3357Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3357Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3357Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3357Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3357Cert : NLICert6 := mkRad2Cert L3357Lo L3357Hi L3357Cq L3357Wq

def L3357W : Fin 6 → PInt := rad2W L3357Cert

theorem L3357W_le : ∀ i, (L3357Cert.wq i).toQ ≤ (L3357W i).toQ := rad2W_le _

theorem L3357W_nonneg : ∀ i, 0 ≤ (L3357Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3357Wq i).toQ := by fin_cases i <;> norm_num [L3357Wq, QR.toQ]
  exact h

theorem L3357Shape : L3357Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3357Hlo : ∀ i, ((L3357Lo i).toQ : ℝ) ≤ ((L3357Cq i).toQ : ℝ) := by
  intro i
  have h : (L3357Lo i).toQ ≤ (L3357Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3357Hhi : ∀ i, ((L3357Cq i).toQ : ℝ) ≤ ((L3357Hi i).toQ : ℝ) := by
  intro i
  have h : (L3357Cq i).toQ ≤ (L3357Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3357Hwlo : ∀ i, ((L3357Cq i).toQ : ℝ) - ((L3357Lo i).toQ : ℝ) ≤ ((L3357Wq i).toQ : ℝ) := by
  intro i
  have h : (L3357Cq i).toQ - (L3357Lo i).toQ ≤ (L3357Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3357Hwhi : ∀ i, ((L3357Hi i).toQ : ℝ) - ((L3357Cq i).toQ : ℝ) ≤ ((L3357Wq i).toQ : ℝ) := by
  intro i
  have h : (L3357Hi i).toQ - (L3357Cq i).toQ ≤ (L3357Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3357Ctx : NLCtx L3357Cert :=
  mkCtx L3357Cert L3357Hlo L3357Hhi L3357Hwlo L3357Hwhi

/-- **The packed terminal accepts `L3357`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3357Term : pCheckTerm L3357W L3357Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3357TermPos : ∀ x ∈ L3357Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3357Ctx) L3357W_le L3357W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3357Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3357Shape pshapes_len)
    L3357Shape hpos hfoldPS L3357Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3357Bank {x : Fin 6 → ℝ} (hx : x ∈ L3357Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3357TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3358 -/

def L3358Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3358Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3358Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3358Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3358Cert : NLICert6 := mkRad2Cert L3358Lo L3358Hi L3358Cq L3358Wq

def L3358W : Fin 6 → PInt := rad2W L3358Cert

theorem L3358W_le : ∀ i, (L3358Cert.wq i).toQ ≤ (L3358W i).toQ := rad2W_le _

theorem L3358W_nonneg : ∀ i, 0 ≤ (L3358Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3358Wq i).toQ := by fin_cases i <;> norm_num [L3358Wq, QR.toQ]
  exact h

theorem L3358Shape : L3358Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3358Hlo : ∀ i, ((L3358Lo i).toQ : ℝ) ≤ ((L3358Cq i).toQ : ℝ) := by
  intro i
  have h : (L3358Lo i).toQ ≤ (L3358Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3358Hhi : ∀ i, ((L3358Cq i).toQ : ℝ) ≤ ((L3358Hi i).toQ : ℝ) := by
  intro i
  have h : (L3358Cq i).toQ ≤ (L3358Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3358Hwlo : ∀ i, ((L3358Cq i).toQ : ℝ) - ((L3358Lo i).toQ : ℝ) ≤ ((L3358Wq i).toQ : ℝ) := by
  intro i
  have h : (L3358Cq i).toQ - (L3358Lo i).toQ ≤ (L3358Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3358Hwhi : ∀ i, ((L3358Hi i).toQ : ℝ) - ((L3358Cq i).toQ : ℝ) ≤ ((L3358Wq i).toQ : ℝ) := by
  intro i
  have h : (L3358Hi i).toQ - (L3358Cq i).toQ ≤ (L3358Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3358Ctx : NLCtx L3358Cert :=
  mkCtx L3358Cert L3358Hlo L3358Hhi L3358Hwlo L3358Hwhi

/-- **The packed terminal accepts `L3358`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3358Term : pCheckTerm L3358W L3358Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3358TermPos : ∀ x ∈ L3358Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3358Ctx) L3358W_le L3358W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3358Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3358Shape pshapes_len)
    L3358Shape hpos hfoldPS L3358Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3358Bank {x : Fin 6 → ℝ} (hx : x ∈ L3358Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3358TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3359 -/

def L3359Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3359Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3359Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3359Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3359Cert : NLICert6 := mkRad2Cert L3359Lo L3359Hi L3359Cq L3359Wq

def L3359W : Fin 6 → PInt := rad2W L3359Cert

theorem L3359W_le : ∀ i, (L3359Cert.wq i).toQ ≤ (L3359W i).toQ := rad2W_le _

theorem L3359W_nonneg : ∀ i, 0 ≤ (L3359Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3359Wq i).toQ := by fin_cases i <;> norm_num [L3359Wq, QR.toQ]
  exact h

theorem L3359Shape : L3359Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3359Hlo : ∀ i, ((L3359Lo i).toQ : ℝ) ≤ ((L3359Cq i).toQ : ℝ) := by
  intro i
  have h : (L3359Lo i).toQ ≤ (L3359Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3359Hhi : ∀ i, ((L3359Cq i).toQ : ℝ) ≤ ((L3359Hi i).toQ : ℝ) := by
  intro i
  have h : (L3359Cq i).toQ ≤ (L3359Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3359Hwlo : ∀ i, ((L3359Cq i).toQ : ℝ) - ((L3359Lo i).toQ : ℝ) ≤ ((L3359Wq i).toQ : ℝ) := by
  intro i
  have h : (L3359Cq i).toQ - (L3359Lo i).toQ ≤ (L3359Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3359Hwhi : ∀ i, ((L3359Hi i).toQ : ℝ) - ((L3359Cq i).toQ : ℝ) ≤ ((L3359Wq i).toQ : ℝ) := by
  intro i
  have h : (L3359Hi i).toQ - (L3359Cq i).toQ ≤ (L3359Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3359Ctx : NLCtx L3359Cert :=
  mkCtx L3359Cert L3359Hlo L3359Hhi L3359Hwlo L3359Hwhi

/-- **The packed terminal accepts `L3359`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3359Term : pCheckTerm L3359W L3359Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3359TermPos : ∀ x ∈ L3359Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3359Ctx) L3359W_le L3359W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3359Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3359Shape pshapes_len)
    L3359Shape hpos hfoldPS L3359Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3359Bank {x : Fin 6 → ℝ} (hx : x ∈ L3359Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3359TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
