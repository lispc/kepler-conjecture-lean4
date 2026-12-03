/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_144 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2304 -/

def L2304Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2304Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2304Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2304Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2304Cert : NLICert6 := mkRad2Cert L2304Lo L2304Hi L2304Cq L2304Wq

def L2304W : Fin 6 → PInt := rad2W L2304Cert

theorem L2304W_le : ∀ i, (L2304Cert.wq i).toQ ≤ (L2304W i).toQ := rad2W_le _

theorem L2304W_nonneg : ∀ i, 0 ≤ (L2304Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2304Wq i).toQ := by fin_cases i <;> norm_num [L2304Wq, QR.toQ]
  exact h

theorem L2304Shape : L2304Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2304Hlo : ∀ i, ((L2304Lo i).toQ : ℝ) ≤ ((L2304Cq i).toQ : ℝ) := by
  intro i
  have h : (L2304Lo i).toQ ≤ (L2304Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2304Hhi : ∀ i, ((L2304Cq i).toQ : ℝ) ≤ ((L2304Hi i).toQ : ℝ) := by
  intro i
  have h : (L2304Cq i).toQ ≤ (L2304Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2304Hwlo : ∀ i, ((L2304Cq i).toQ : ℝ) - ((L2304Lo i).toQ : ℝ) ≤ ((L2304Wq i).toQ : ℝ) := by
  intro i
  have h : (L2304Cq i).toQ - (L2304Lo i).toQ ≤ (L2304Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2304Hwhi : ∀ i, ((L2304Hi i).toQ : ℝ) - ((L2304Cq i).toQ : ℝ) ≤ ((L2304Wq i).toQ : ℝ) := by
  intro i
  have h : (L2304Hi i).toQ - (L2304Cq i).toQ ≤ (L2304Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2304Ctx : NLCtx L2304Cert :=
  mkCtx L2304Cert L2304Hlo L2304Hhi L2304Hwlo L2304Hwhi

/-- **The packed terminal accepts `L2304`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2304Term : pCheckTerm L2304W L2304Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2304TermPos : ∀ x ∈ L2304Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2304Ctx) L2304W_le L2304W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2304Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2304Shape pshapes_len)
    L2304Shape hpos hfoldPS L2304Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2304Bank {x : Fin 6 → ℝ} (hx : x ∈ L2304Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2304TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2305 -/

def L2305Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2305Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2305Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2305Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2305Cert : NLICert6 := mkRad2Cert L2305Lo L2305Hi L2305Cq L2305Wq

def L2305W : Fin 6 → PInt := rad2W L2305Cert

theorem L2305W_le : ∀ i, (L2305Cert.wq i).toQ ≤ (L2305W i).toQ := rad2W_le _

theorem L2305W_nonneg : ∀ i, 0 ≤ (L2305Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2305Wq i).toQ := by fin_cases i <;> norm_num [L2305Wq, QR.toQ]
  exact h

theorem L2305Shape : L2305Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2305Hlo : ∀ i, ((L2305Lo i).toQ : ℝ) ≤ ((L2305Cq i).toQ : ℝ) := by
  intro i
  have h : (L2305Lo i).toQ ≤ (L2305Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2305Hhi : ∀ i, ((L2305Cq i).toQ : ℝ) ≤ ((L2305Hi i).toQ : ℝ) := by
  intro i
  have h : (L2305Cq i).toQ ≤ (L2305Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2305Hwlo : ∀ i, ((L2305Cq i).toQ : ℝ) - ((L2305Lo i).toQ : ℝ) ≤ ((L2305Wq i).toQ : ℝ) := by
  intro i
  have h : (L2305Cq i).toQ - (L2305Lo i).toQ ≤ (L2305Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2305Hwhi : ∀ i, ((L2305Hi i).toQ : ℝ) - ((L2305Cq i).toQ : ℝ) ≤ ((L2305Wq i).toQ : ℝ) := by
  intro i
  have h : (L2305Hi i).toQ - (L2305Cq i).toQ ≤ (L2305Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2305Ctx : NLCtx L2305Cert :=
  mkCtx L2305Cert L2305Hlo L2305Hhi L2305Hwlo L2305Hwhi

/-- **The packed terminal accepts `L2305`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2305Term : pCheckTerm L2305W L2305Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2305TermPos : ∀ x ∈ L2305Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2305Ctx) L2305W_le L2305W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2305Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2305Shape pshapes_len)
    L2305Shape hpos hfoldPS L2305Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2305Bank {x : Fin 6 → ℝ} (hx : x ∈ L2305Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2305TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2306 -/

def L2306Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2306Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2306Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2306Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2306Cert : NLICert6 := mkRad2Cert L2306Lo L2306Hi L2306Cq L2306Wq

def L2306W : Fin 6 → PInt := rad2W L2306Cert

theorem L2306W_le : ∀ i, (L2306Cert.wq i).toQ ≤ (L2306W i).toQ := rad2W_le _

theorem L2306W_nonneg : ∀ i, 0 ≤ (L2306Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2306Wq i).toQ := by fin_cases i <;> norm_num [L2306Wq, QR.toQ]
  exact h

theorem L2306Shape : L2306Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2306Hlo : ∀ i, ((L2306Lo i).toQ : ℝ) ≤ ((L2306Cq i).toQ : ℝ) := by
  intro i
  have h : (L2306Lo i).toQ ≤ (L2306Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2306Hhi : ∀ i, ((L2306Cq i).toQ : ℝ) ≤ ((L2306Hi i).toQ : ℝ) := by
  intro i
  have h : (L2306Cq i).toQ ≤ (L2306Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2306Hwlo : ∀ i, ((L2306Cq i).toQ : ℝ) - ((L2306Lo i).toQ : ℝ) ≤ ((L2306Wq i).toQ : ℝ) := by
  intro i
  have h : (L2306Cq i).toQ - (L2306Lo i).toQ ≤ (L2306Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2306Hwhi : ∀ i, ((L2306Hi i).toQ : ℝ) - ((L2306Cq i).toQ : ℝ) ≤ ((L2306Wq i).toQ : ℝ) := by
  intro i
  have h : (L2306Hi i).toQ - (L2306Cq i).toQ ≤ (L2306Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2306Ctx : NLCtx L2306Cert :=
  mkCtx L2306Cert L2306Hlo L2306Hhi L2306Hwlo L2306Hwhi

/-- **The packed terminal accepts `L2306`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2306Term : pCheckTerm L2306W L2306Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2306TermPos : ∀ x ∈ L2306Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2306Ctx) L2306W_le L2306W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2306Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2306Shape pshapes_len)
    L2306Shape hpos hfoldPS L2306Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2306Bank {x : Fin 6 → ℝ} (hx : x ∈ L2306Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2306TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2307 -/

def L2307Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2307Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2307Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2307Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2307Cert : NLICert6 := mkRad2Cert L2307Lo L2307Hi L2307Cq L2307Wq

def L2307W : Fin 6 → PInt := rad2W L2307Cert

theorem L2307W_le : ∀ i, (L2307Cert.wq i).toQ ≤ (L2307W i).toQ := rad2W_le _

theorem L2307W_nonneg : ∀ i, 0 ≤ (L2307Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2307Wq i).toQ := by fin_cases i <;> norm_num [L2307Wq, QR.toQ]
  exact h

theorem L2307Shape : L2307Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2307Hlo : ∀ i, ((L2307Lo i).toQ : ℝ) ≤ ((L2307Cq i).toQ : ℝ) := by
  intro i
  have h : (L2307Lo i).toQ ≤ (L2307Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2307Hhi : ∀ i, ((L2307Cq i).toQ : ℝ) ≤ ((L2307Hi i).toQ : ℝ) := by
  intro i
  have h : (L2307Cq i).toQ ≤ (L2307Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2307Hwlo : ∀ i, ((L2307Cq i).toQ : ℝ) - ((L2307Lo i).toQ : ℝ) ≤ ((L2307Wq i).toQ : ℝ) := by
  intro i
  have h : (L2307Cq i).toQ - (L2307Lo i).toQ ≤ (L2307Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2307Hwhi : ∀ i, ((L2307Hi i).toQ : ℝ) - ((L2307Cq i).toQ : ℝ) ≤ ((L2307Wq i).toQ : ℝ) := by
  intro i
  have h : (L2307Hi i).toQ - (L2307Cq i).toQ ≤ (L2307Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2307Ctx : NLCtx L2307Cert :=
  mkCtx L2307Cert L2307Hlo L2307Hhi L2307Hwlo L2307Hwhi

/-- **The packed terminal accepts `L2307`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2307Term : pCheckTerm L2307W L2307Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2307TermPos : ∀ x ∈ L2307Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2307Ctx) L2307W_le L2307W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2307Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2307Shape pshapes_len)
    L2307Shape hpos hfoldPS L2307Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2307Bank {x : Fin 6 → ℝ} (hx : x ∈ L2307Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2307TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2308 -/

def L2308Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2308Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2308Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2308Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2308Cert : NLICert6 := mkRad2Cert L2308Lo L2308Hi L2308Cq L2308Wq

def L2308W : Fin 6 → PInt := rad2W L2308Cert

theorem L2308W_le : ∀ i, (L2308Cert.wq i).toQ ≤ (L2308W i).toQ := rad2W_le _

theorem L2308W_nonneg : ∀ i, 0 ≤ (L2308Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2308Wq i).toQ := by fin_cases i <;> norm_num [L2308Wq, QR.toQ]
  exact h

theorem L2308Shape : L2308Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2308Hlo : ∀ i, ((L2308Lo i).toQ : ℝ) ≤ ((L2308Cq i).toQ : ℝ) := by
  intro i
  have h : (L2308Lo i).toQ ≤ (L2308Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2308Hhi : ∀ i, ((L2308Cq i).toQ : ℝ) ≤ ((L2308Hi i).toQ : ℝ) := by
  intro i
  have h : (L2308Cq i).toQ ≤ (L2308Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2308Hwlo : ∀ i, ((L2308Cq i).toQ : ℝ) - ((L2308Lo i).toQ : ℝ) ≤ ((L2308Wq i).toQ : ℝ) := by
  intro i
  have h : (L2308Cq i).toQ - (L2308Lo i).toQ ≤ (L2308Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2308Hwhi : ∀ i, ((L2308Hi i).toQ : ℝ) - ((L2308Cq i).toQ : ℝ) ≤ ((L2308Wq i).toQ : ℝ) := by
  intro i
  have h : (L2308Hi i).toQ - (L2308Cq i).toQ ≤ (L2308Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2308Ctx : NLCtx L2308Cert :=
  mkCtx L2308Cert L2308Hlo L2308Hhi L2308Hwlo L2308Hwhi

/-- **The packed terminal accepts `L2308`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2308Term : pCheckTerm L2308W L2308Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2308TermPos : ∀ x ∈ L2308Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2308Ctx) L2308W_le L2308W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2308Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2308Shape pshapes_len)
    L2308Shape hpos hfoldPS L2308Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2308Bank {x : Fin 6 → ℝ} (hx : x ∈ L2308Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2308TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2309 -/

def L2309Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2309Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2309Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2309Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2309Cert : NLICert6 := mkRad2Cert L2309Lo L2309Hi L2309Cq L2309Wq

def L2309W : Fin 6 → PInt := rad2W L2309Cert

theorem L2309W_le : ∀ i, (L2309Cert.wq i).toQ ≤ (L2309W i).toQ := rad2W_le _

theorem L2309W_nonneg : ∀ i, 0 ≤ (L2309Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2309Wq i).toQ := by fin_cases i <;> norm_num [L2309Wq, QR.toQ]
  exact h

theorem L2309Shape : L2309Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2309Hlo : ∀ i, ((L2309Lo i).toQ : ℝ) ≤ ((L2309Cq i).toQ : ℝ) := by
  intro i
  have h : (L2309Lo i).toQ ≤ (L2309Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2309Hhi : ∀ i, ((L2309Cq i).toQ : ℝ) ≤ ((L2309Hi i).toQ : ℝ) := by
  intro i
  have h : (L2309Cq i).toQ ≤ (L2309Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2309Hwlo : ∀ i, ((L2309Cq i).toQ : ℝ) - ((L2309Lo i).toQ : ℝ) ≤ ((L2309Wq i).toQ : ℝ) := by
  intro i
  have h : (L2309Cq i).toQ - (L2309Lo i).toQ ≤ (L2309Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2309Hwhi : ∀ i, ((L2309Hi i).toQ : ℝ) - ((L2309Cq i).toQ : ℝ) ≤ ((L2309Wq i).toQ : ℝ) := by
  intro i
  have h : (L2309Hi i).toQ - (L2309Cq i).toQ ≤ (L2309Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2309Ctx : NLCtx L2309Cert :=
  mkCtx L2309Cert L2309Hlo L2309Hhi L2309Hwlo L2309Hwhi

/-- **The packed terminal accepts `L2309`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2309Term : pCheckTerm L2309W L2309Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2309TermPos : ∀ x ∈ L2309Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2309Ctx) L2309W_le L2309W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2309Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2309Shape pshapes_len)
    L2309Shape hpos hfoldPS L2309Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2309Bank {x : Fin 6 → ℝ} (hx : x ∈ L2309Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2309TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2310 -/

def L2310Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2310Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2310Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2310Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2310Cert : NLICert6 := mkRad2Cert L2310Lo L2310Hi L2310Cq L2310Wq

def L2310W : Fin 6 → PInt := rad2W L2310Cert

theorem L2310W_le : ∀ i, (L2310Cert.wq i).toQ ≤ (L2310W i).toQ := rad2W_le _

theorem L2310W_nonneg : ∀ i, 0 ≤ (L2310Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2310Wq i).toQ := by fin_cases i <;> norm_num [L2310Wq, QR.toQ]
  exact h

theorem L2310Shape : L2310Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2310Hlo : ∀ i, ((L2310Lo i).toQ : ℝ) ≤ ((L2310Cq i).toQ : ℝ) := by
  intro i
  have h : (L2310Lo i).toQ ≤ (L2310Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2310Hhi : ∀ i, ((L2310Cq i).toQ : ℝ) ≤ ((L2310Hi i).toQ : ℝ) := by
  intro i
  have h : (L2310Cq i).toQ ≤ (L2310Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2310Hwlo : ∀ i, ((L2310Cq i).toQ : ℝ) - ((L2310Lo i).toQ : ℝ) ≤ ((L2310Wq i).toQ : ℝ) := by
  intro i
  have h : (L2310Cq i).toQ - (L2310Lo i).toQ ≤ (L2310Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2310Hwhi : ∀ i, ((L2310Hi i).toQ : ℝ) - ((L2310Cq i).toQ : ℝ) ≤ ((L2310Wq i).toQ : ℝ) := by
  intro i
  have h : (L2310Hi i).toQ - (L2310Cq i).toQ ≤ (L2310Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2310Ctx : NLCtx L2310Cert :=
  mkCtx L2310Cert L2310Hlo L2310Hhi L2310Hwlo L2310Hwhi

/-- **The packed terminal accepts `L2310`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2310Term : pCheckTerm L2310W L2310Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2310TermPos : ∀ x ∈ L2310Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2310Ctx) L2310W_le L2310W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2310Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2310Shape pshapes_len)
    L2310Shape hpos hfoldPS L2310Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2310Bank {x : Fin 6 → ℝ} (hx : x ∈ L2310Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2310TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2311 -/

def L2311Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2311Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2311Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2311Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2311Cert : NLICert6 := mkRad2Cert L2311Lo L2311Hi L2311Cq L2311Wq

def L2311W : Fin 6 → PInt := rad2W L2311Cert

theorem L2311W_le : ∀ i, (L2311Cert.wq i).toQ ≤ (L2311W i).toQ := rad2W_le _

theorem L2311W_nonneg : ∀ i, 0 ≤ (L2311Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2311Wq i).toQ := by fin_cases i <;> norm_num [L2311Wq, QR.toQ]
  exact h

theorem L2311Shape : L2311Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2311Hlo : ∀ i, ((L2311Lo i).toQ : ℝ) ≤ ((L2311Cq i).toQ : ℝ) := by
  intro i
  have h : (L2311Lo i).toQ ≤ (L2311Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2311Hhi : ∀ i, ((L2311Cq i).toQ : ℝ) ≤ ((L2311Hi i).toQ : ℝ) := by
  intro i
  have h : (L2311Cq i).toQ ≤ (L2311Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2311Hwlo : ∀ i, ((L2311Cq i).toQ : ℝ) - ((L2311Lo i).toQ : ℝ) ≤ ((L2311Wq i).toQ : ℝ) := by
  intro i
  have h : (L2311Cq i).toQ - (L2311Lo i).toQ ≤ (L2311Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2311Hwhi : ∀ i, ((L2311Hi i).toQ : ℝ) - ((L2311Cq i).toQ : ℝ) ≤ ((L2311Wq i).toQ : ℝ) := by
  intro i
  have h : (L2311Hi i).toQ - (L2311Cq i).toQ ≤ (L2311Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2311Ctx : NLCtx L2311Cert :=
  mkCtx L2311Cert L2311Hlo L2311Hhi L2311Hwlo L2311Hwhi

/-- **The packed terminal accepts `L2311`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2311Term : pCheckTerm L2311W L2311Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2311TermPos : ∀ x ∈ L2311Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2311Ctx) L2311W_le L2311W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2311Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2311Shape pshapes_len)
    L2311Shape hpos hfoldPS L2311Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2311Bank {x : Fin 6 → ℝ} (hx : x ∈ L2311Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2311TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2312 -/

def L2312Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2312Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2312Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2312Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2312Cert : NLICert6 := mkRad2Cert L2312Lo L2312Hi L2312Cq L2312Wq

def L2312W : Fin 6 → PInt := rad2W L2312Cert

theorem L2312W_le : ∀ i, (L2312Cert.wq i).toQ ≤ (L2312W i).toQ := rad2W_le _

theorem L2312W_nonneg : ∀ i, 0 ≤ (L2312Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2312Wq i).toQ := by fin_cases i <;> norm_num [L2312Wq, QR.toQ]
  exact h

theorem L2312Shape : L2312Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2312Hlo : ∀ i, ((L2312Lo i).toQ : ℝ) ≤ ((L2312Cq i).toQ : ℝ) := by
  intro i
  have h : (L2312Lo i).toQ ≤ (L2312Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2312Hhi : ∀ i, ((L2312Cq i).toQ : ℝ) ≤ ((L2312Hi i).toQ : ℝ) := by
  intro i
  have h : (L2312Cq i).toQ ≤ (L2312Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2312Hwlo : ∀ i, ((L2312Cq i).toQ : ℝ) - ((L2312Lo i).toQ : ℝ) ≤ ((L2312Wq i).toQ : ℝ) := by
  intro i
  have h : (L2312Cq i).toQ - (L2312Lo i).toQ ≤ (L2312Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2312Hwhi : ∀ i, ((L2312Hi i).toQ : ℝ) - ((L2312Cq i).toQ : ℝ) ≤ ((L2312Wq i).toQ : ℝ) := by
  intro i
  have h : (L2312Hi i).toQ - (L2312Cq i).toQ ≤ (L2312Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2312Ctx : NLCtx L2312Cert :=
  mkCtx L2312Cert L2312Hlo L2312Hhi L2312Hwlo L2312Hwhi

/-- **The packed terminal accepts `L2312`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2312Term : pCheckTerm L2312W L2312Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2312TermPos : ∀ x ∈ L2312Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2312Ctx) L2312W_le L2312W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2312Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2312Shape pshapes_len)
    L2312Shape hpos hfoldPS L2312Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2312Bank {x : Fin 6 → ℝ} (hx : x ∈ L2312Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2312TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2313 -/

def L2313Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2313Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2313Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2313Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2313Cert : NLICert6 := mkRad2Cert L2313Lo L2313Hi L2313Cq L2313Wq

def L2313W : Fin 6 → PInt := rad2W L2313Cert

theorem L2313W_le : ∀ i, (L2313Cert.wq i).toQ ≤ (L2313W i).toQ := rad2W_le _

theorem L2313W_nonneg : ∀ i, 0 ≤ (L2313Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2313Wq i).toQ := by fin_cases i <;> norm_num [L2313Wq, QR.toQ]
  exact h

theorem L2313Shape : L2313Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2313Hlo : ∀ i, ((L2313Lo i).toQ : ℝ) ≤ ((L2313Cq i).toQ : ℝ) := by
  intro i
  have h : (L2313Lo i).toQ ≤ (L2313Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2313Hhi : ∀ i, ((L2313Cq i).toQ : ℝ) ≤ ((L2313Hi i).toQ : ℝ) := by
  intro i
  have h : (L2313Cq i).toQ ≤ (L2313Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2313Hwlo : ∀ i, ((L2313Cq i).toQ : ℝ) - ((L2313Lo i).toQ : ℝ) ≤ ((L2313Wq i).toQ : ℝ) := by
  intro i
  have h : (L2313Cq i).toQ - (L2313Lo i).toQ ≤ (L2313Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2313Hwhi : ∀ i, ((L2313Hi i).toQ : ℝ) - ((L2313Cq i).toQ : ℝ) ≤ ((L2313Wq i).toQ : ℝ) := by
  intro i
  have h : (L2313Hi i).toQ - (L2313Cq i).toQ ≤ (L2313Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2313Ctx : NLCtx L2313Cert :=
  mkCtx L2313Cert L2313Hlo L2313Hhi L2313Hwlo L2313Hwhi

/-- **The packed terminal accepts `L2313`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2313Term : pCheckTerm L2313W L2313Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2313TermPos : ∀ x ∈ L2313Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2313Ctx) L2313W_le L2313W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2313Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2313Shape pshapes_len)
    L2313Shape hpos hfoldPS L2313Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2313Bank {x : Fin 6 → ℝ} (hx : x ∈ L2313Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2313TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2314 -/

def L2314Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2314Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2314Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2314Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2314Cert : NLICert6 := mkRad2Cert L2314Lo L2314Hi L2314Cq L2314Wq

def L2314W : Fin 6 → PInt := rad2W L2314Cert

theorem L2314W_le : ∀ i, (L2314Cert.wq i).toQ ≤ (L2314W i).toQ := rad2W_le _

theorem L2314W_nonneg : ∀ i, 0 ≤ (L2314Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2314Wq i).toQ := by fin_cases i <;> norm_num [L2314Wq, QR.toQ]
  exact h

theorem L2314Shape : L2314Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2314Hlo : ∀ i, ((L2314Lo i).toQ : ℝ) ≤ ((L2314Cq i).toQ : ℝ) := by
  intro i
  have h : (L2314Lo i).toQ ≤ (L2314Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2314Hhi : ∀ i, ((L2314Cq i).toQ : ℝ) ≤ ((L2314Hi i).toQ : ℝ) := by
  intro i
  have h : (L2314Cq i).toQ ≤ (L2314Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2314Hwlo : ∀ i, ((L2314Cq i).toQ : ℝ) - ((L2314Lo i).toQ : ℝ) ≤ ((L2314Wq i).toQ : ℝ) := by
  intro i
  have h : (L2314Cq i).toQ - (L2314Lo i).toQ ≤ (L2314Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2314Hwhi : ∀ i, ((L2314Hi i).toQ : ℝ) - ((L2314Cq i).toQ : ℝ) ≤ ((L2314Wq i).toQ : ℝ) := by
  intro i
  have h : (L2314Hi i).toQ - (L2314Cq i).toQ ≤ (L2314Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2314Ctx : NLCtx L2314Cert :=
  mkCtx L2314Cert L2314Hlo L2314Hhi L2314Hwlo L2314Hwhi

/-- **The packed terminal accepts `L2314`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2314Term : pCheckTerm L2314W L2314Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2314TermPos : ∀ x ∈ L2314Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2314Ctx) L2314W_le L2314W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2314Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2314Shape pshapes_len)
    L2314Shape hpos hfoldPS L2314Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2314Bank {x : Fin 6 → ℝ} (hx : x ∈ L2314Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2314TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2315 -/

def L2315Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2315Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2315Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2315Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2315Cert : NLICert6 := mkRad2Cert L2315Lo L2315Hi L2315Cq L2315Wq

def L2315W : Fin 6 → PInt := rad2W L2315Cert

theorem L2315W_le : ∀ i, (L2315Cert.wq i).toQ ≤ (L2315W i).toQ := rad2W_le _

theorem L2315W_nonneg : ∀ i, 0 ≤ (L2315Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2315Wq i).toQ := by fin_cases i <;> norm_num [L2315Wq, QR.toQ]
  exact h

theorem L2315Shape : L2315Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2315Hlo : ∀ i, ((L2315Lo i).toQ : ℝ) ≤ ((L2315Cq i).toQ : ℝ) := by
  intro i
  have h : (L2315Lo i).toQ ≤ (L2315Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2315Hhi : ∀ i, ((L2315Cq i).toQ : ℝ) ≤ ((L2315Hi i).toQ : ℝ) := by
  intro i
  have h : (L2315Cq i).toQ ≤ (L2315Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2315Hwlo : ∀ i, ((L2315Cq i).toQ : ℝ) - ((L2315Lo i).toQ : ℝ) ≤ ((L2315Wq i).toQ : ℝ) := by
  intro i
  have h : (L2315Cq i).toQ - (L2315Lo i).toQ ≤ (L2315Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2315Hwhi : ∀ i, ((L2315Hi i).toQ : ℝ) - ((L2315Cq i).toQ : ℝ) ≤ ((L2315Wq i).toQ : ℝ) := by
  intro i
  have h : (L2315Hi i).toQ - (L2315Cq i).toQ ≤ (L2315Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2315Ctx : NLCtx L2315Cert :=
  mkCtx L2315Cert L2315Hlo L2315Hhi L2315Hwlo L2315Hwhi

/-- **The packed terminal accepts `L2315`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2315Term : pCheckTerm L2315W L2315Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2315TermPos : ∀ x ∈ L2315Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2315Ctx) L2315W_le L2315W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2315Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2315Shape pshapes_len)
    L2315Shape hpos hfoldPS L2315Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2315Bank {x : Fin 6 → ℝ} (hx : x ∈ L2315Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2315TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2316 -/

def L2316Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2316Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2316Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2316Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2316Cert : NLICert6 := mkRad2Cert L2316Lo L2316Hi L2316Cq L2316Wq

def L2316W : Fin 6 → PInt := rad2W L2316Cert

theorem L2316W_le : ∀ i, (L2316Cert.wq i).toQ ≤ (L2316W i).toQ := rad2W_le _

theorem L2316W_nonneg : ∀ i, 0 ≤ (L2316Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2316Wq i).toQ := by fin_cases i <;> norm_num [L2316Wq, QR.toQ]
  exact h

theorem L2316Shape : L2316Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2316Hlo : ∀ i, ((L2316Lo i).toQ : ℝ) ≤ ((L2316Cq i).toQ : ℝ) := by
  intro i
  have h : (L2316Lo i).toQ ≤ (L2316Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2316Hhi : ∀ i, ((L2316Cq i).toQ : ℝ) ≤ ((L2316Hi i).toQ : ℝ) := by
  intro i
  have h : (L2316Cq i).toQ ≤ (L2316Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2316Hwlo : ∀ i, ((L2316Cq i).toQ : ℝ) - ((L2316Lo i).toQ : ℝ) ≤ ((L2316Wq i).toQ : ℝ) := by
  intro i
  have h : (L2316Cq i).toQ - (L2316Lo i).toQ ≤ (L2316Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2316Hwhi : ∀ i, ((L2316Hi i).toQ : ℝ) - ((L2316Cq i).toQ : ℝ) ≤ ((L2316Wq i).toQ : ℝ) := by
  intro i
  have h : (L2316Hi i).toQ - (L2316Cq i).toQ ≤ (L2316Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2316Ctx : NLCtx L2316Cert :=
  mkCtx L2316Cert L2316Hlo L2316Hhi L2316Hwlo L2316Hwhi

/-- **The packed terminal accepts `L2316`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2316Term : pCheckTerm L2316W L2316Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2316TermPos : ∀ x ∈ L2316Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2316Ctx) L2316W_le L2316W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2316Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2316Shape pshapes_len)
    L2316Shape hpos hfoldPS L2316Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2316Bank {x : Fin 6 → ℝ} (hx : x ∈ L2316Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2316TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2317 -/

def L2317Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2317Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2317Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2317Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2317Cert : NLICert6 := mkRad2Cert L2317Lo L2317Hi L2317Cq L2317Wq

def L2317W : Fin 6 → PInt := rad2W L2317Cert

theorem L2317W_le : ∀ i, (L2317Cert.wq i).toQ ≤ (L2317W i).toQ := rad2W_le _

theorem L2317W_nonneg : ∀ i, 0 ≤ (L2317Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2317Wq i).toQ := by fin_cases i <;> norm_num [L2317Wq, QR.toQ]
  exact h

theorem L2317Shape : L2317Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2317Hlo : ∀ i, ((L2317Lo i).toQ : ℝ) ≤ ((L2317Cq i).toQ : ℝ) := by
  intro i
  have h : (L2317Lo i).toQ ≤ (L2317Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2317Hhi : ∀ i, ((L2317Cq i).toQ : ℝ) ≤ ((L2317Hi i).toQ : ℝ) := by
  intro i
  have h : (L2317Cq i).toQ ≤ (L2317Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2317Hwlo : ∀ i, ((L2317Cq i).toQ : ℝ) - ((L2317Lo i).toQ : ℝ) ≤ ((L2317Wq i).toQ : ℝ) := by
  intro i
  have h : (L2317Cq i).toQ - (L2317Lo i).toQ ≤ (L2317Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2317Hwhi : ∀ i, ((L2317Hi i).toQ : ℝ) - ((L2317Cq i).toQ : ℝ) ≤ ((L2317Wq i).toQ : ℝ) := by
  intro i
  have h : (L2317Hi i).toQ - (L2317Cq i).toQ ≤ (L2317Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2317Ctx : NLCtx L2317Cert :=
  mkCtx L2317Cert L2317Hlo L2317Hhi L2317Hwlo L2317Hwhi

/-- **The packed terminal accepts `L2317`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2317Term : pCheckTerm L2317W L2317Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2317TermPos : ∀ x ∈ L2317Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2317Ctx) L2317W_le L2317W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2317Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2317Shape pshapes_len)
    L2317Shape hpos hfoldPS L2317Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2317Bank {x : Fin 6 → ℝ} (hx : x ∈ L2317Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2317TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2318 -/

def L2318Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2318Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2318Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2318Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2318Cert : NLICert6 := mkRad2Cert L2318Lo L2318Hi L2318Cq L2318Wq

def L2318W : Fin 6 → PInt := rad2W L2318Cert

theorem L2318W_le : ∀ i, (L2318Cert.wq i).toQ ≤ (L2318W i).toQ := rad2W_le _

theorem L2318W_nonneg : ∀ i, 0 ≤ (L2318Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2318Wq i).toQ := by fin_cases i <;> norm_num [L2318Wq, QR.toQ]
  exact h

theorem L2318Shape : L2318Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2318Hlo : ∀ i, ((L2318Lo i).toQ : ℝ) ≤ ((L2318Cq i).toQ : ℝ) := by
  intro i
  have h : (L2318Lo i).toQ ≤ (L2318Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2318Hhi : ∀ i, ((L2318Cq i).toQ : ℝ) ≤ ((L2318Hi i).toQ : ℝ) := by
  intro i
  have h : (L2318Cq i).toQ ≤ (L2318Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2318Hwlo : ∀ i, ((L2318Cq i).toQ : ℝ) - ((L2318Lo i).toQ : ℝ) ≤ ((L2318Wq i).toQ : ℝ) := by
  intro i
  have h : (L2318Cq i).toQ - (L2318Lo i).toQ ≤ (L2318Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2318Hwhi : ∀ i, ((L2318Hi i).toQ : ℝ) - ((L2318Cq i).toQ : ℝ) ≤ ((L2318Wq i).toQ : ℝ) := by
  intro i
  have h : (L2318Hi i).toQ - (L2318Cq i).toQ ≤ (L2318Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2318Ctx : NLCtx L2318Cert :=
  mkCtx L2318Cert L2318Hlo L2318Hhi L2318Hwlo L2318Hwhi

/-- **The packed terminal accepts `L2318`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2318Term : pCheckTerm L2318W L2318Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2318TermPos : ∀ x ∈ L2318Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2318Ctx) L2318W_le L2318W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2318Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2318Shape pshapes_len)
    L2318Shape hpos hfoldPS L2318Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2318Bank {x : Fin 6 → ℝ} (hx : x ∈ L2318Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2318TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2319 -/

def L2319Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2319Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2319Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2319Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2319Cert : NLICert6 := mkRad2Cert L2319Lo L2319Hi L2319Cq L2319Wq

def L2319W : Fin 6 → PInt := rad2W L2319Cert

theorem L2319W_le : ∀ i, (L2319Cert.wq i).toQ ≤ (L2319W i).toQ := rad2W_le _

theorem L2319W_nonneg : ∀ i, 0 ≤ (L2319Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2319Wq i).toQ := by fin_cases i <;> norm_num [L2319Wq, QR.toQ]
  exact h

theorem L2319Shape : L2319Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2319Hlo : ∀ i, ((L2319Lo i).toQ : ℝ) ≤ ((L2319Cq i).toQ : ℝ) := by
  intro i
  have h : (L2319Lo i).toQ ≤ (L2319Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2319Hhi : ∀ i, ((L2319Cq i).toQ : ℝ) ≤ ((L2319Hi i).toQ : ℝ) := by
  intro i
  have h : (L2319Cq i).toQ ≤ (L2319Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2319Hwlo : ∀ i, ((L2319Cq i).toQ : ℝ) - ((L2319Lo i).toQ : ℝ) ≤ ((L2319Wq i).toQ : ℝ) := by
  intro i
  have h : (L2319Cq i).toQ - (L2319Lo i).toQ ≤ (L2319Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2319Hwhi : ∀ i, ((L2319Hi i).toQ : ℝ) - ((L2319Cq i).toQ : ℝ) ≤ ((L2319Wq i).toQ : ℝ) := by
  intro i
  have h : (L2319Hi i).toQ - (L2319Cq i).toQ ≤ (L2319Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2319Ctx : NLCtx L2319Cert :=
  mkCtx L2319Cert L2319Hlo L2319Hhi L2319Hwlo L2319Hwhi

/-- **The packed terminal accepts `L2319`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2319Term : pCheckTerm L2319W L2319Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2319TermPos : ∀ x ∈ L2319Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2319Ctx) L2319W_le L2319W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2319Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2319Shape pshapes_len)
    L2319Shape hpos hfoldPS L2319Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2319Bank {x : Fin 6 → ℝ} (hx : x ∈ L2319Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2319TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
