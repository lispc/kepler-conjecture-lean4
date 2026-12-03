/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_206 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3296 -/

def L3296Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3296Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3296Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(42897 : Int), 19999⟩]
def L3296Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3296Cert : NLICert6 := mkRad2Cert L3296Lo L3296Hi L3296Cq L3296Wq

def L3296W : Fin 6 → PInt := rad2W L3296Cert

theorem L3296W_le : ∀ i, (L3296Cert.wq i).toQ ≤ (L3296W i).toQ := rad2W_le _

theorem L3296W_nonneg : ∀ i, 0 ≤ (L3296Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3296Wq i).toQ := by fin_cases i <;> norm_num [L3296Wq, QR.toQ]
  exact h

theorem L3296Shape : L3296Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3296Hlo : ∀ i, ((L3296Lo i).toQ : ℝ) ≤ ((L3296Cq i).toQ : ℝ) := by
  intro i
  have h : (L3296Lo i).toQ ≤ (L3296Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3296Hhi : ∀ i, ((L3296Cq i).toQ : ℝ) ≤ ((L3296Hi i).toQ : ℝ) := by
  intro i
  have h : (L3296Cq i).toQ ≤ (L3296Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3296Hwlo : ∀ i, ((L3296Cq i).toQ : ℝ) - ((L3296Lo i).toQ : ℝ) ≤ ((L3296Wq i).toQ : ℝ) := by
  intro i
  have h : (L3296Cq i).toQ - (L3296Lo i).toQ ≤ (L3296Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3296Hwhi : ∀ i, ((L3296Hi i).toQ : ℝ) - ((L3296Cq i).toQ : ℝ) ≤ ((L3296Wq i).toQ : ℝ) := by
  intro i
  have h : (L3296Hi i).toQ - (L3296Cq i).toQ ≤ (L3296Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3296Ctx : NLCtx L3296Cert :=
  mkCtx L3296Cert L3296Hlo L3296Hhi L3296Hwlo L3296Hwhi

/-- **The packed terminal accepts `L3296`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3296Term : pCheckTerm L3296W L3296Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3296TermPos : ∀ x ∈ L3296Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3296Ctx) L3296W_le L3296W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3296Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3296Shape pshapes_len)
    L3296Shape hpos hfoldPS L3296Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3296Bank {x : Fin 6 → ℝ} (hx : x ∈ L3296Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3296TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3297 -/

def L3297Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3297Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3297Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3297Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3297Cert : NLICert6 := mkRad2Cert L3297Lo L3297Hi L3297Cq L3297Wq

def L3297W : Fin 6 → PInt := rad2W L3297Cert

theorem L3297W_le : ∀ i, (L3297Cert.wq i).toQ ≤ (L3297W i).toQ := rad2W_le _

theorem L3297W_nonneg : ∀ i, 0 ≤ (L3297Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3297Wq i).toQ := by fin_cases i <;> norm_num [L3297Wq, QR.toQ]
  exact h

theorem L3297Shape : L3297Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3297Hlo : ∀ i, ((L3297Lo i).toQ : ℝ) ≤ ((L3297Cq i).toQ : ℝ) := by
  intro i
  have h : (L3297Lo i).toQ ≤ (L3297Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3297Hhi : ∀ i, ((L3297Cq i).toQ : ℝ) ≤ ((L3297Hi i).toQ : ℝ) := by
  intro i
  have h : (L3297Cq i).toQ ≤ (L3297Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3297Hwlo : ∀ i, ((L3297Cq i).toQ : ℝ) - ((L3297Lo i).toQ : ℝ) ≤ ((L3297Wq i).toQ : ℝ) := by
  intro i
  have h : (L3297Cq i).toQ - (L3297Lo i).toQ ≤ (L3297Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3297Hwhi : ∀ i, ((L3297Hi i).toQ : ℝ) - ((L3297Cq i).toQ : ℝ) ≤ ((L3297Wq i).toQ : ℝ) := by
  intro i
  have h : (L3297Hi i).toQ - (L3297Cq i).toQ ≤ (L3297Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3297Ctx : NLCtx L3297Cert :=
  mkCtx L3297Cert L3297Hlo L3297Hhi L3297Hwlo L3297Hwhi

/-- **The packed terminal accepts `L3297`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3297Term : pCheckTerm L3297W L3297Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3297TermPos : ∀ x ∈ L3297Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3297Ctx) L3297W_le L3297W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3297Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3297Shape pshapes_len)
    L3297Shape hpos hfoldPS L3297Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3297Bank {x : Fin 6 → ℝ} (hx : x ∈ L3297Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3297TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3298 -/

def L3298Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3298Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3298Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3298Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3298Cert : NLICert6 := mkRad2Cert L3298Lo L3298Hi L3298Cq L3298Wq

def L3298W : Fin 6 → PInt := rad2W L3298Cert

theorem L3298W_le : ∀ i, (L3298Cert.wq i).toQ ≤ (L3298W i).toQ := rad2W_le _

theorem L3298W_nonneg : ∀ i, 0 ≤ (L3298Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3298Wq i).toQ := by fin_cases i <;> norm_num [L3298Wq, QR.toQ]
  exact h

theorem L3298Shape : L3298Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3298Hlo : ∀ i, ((L3298Lo i).toQ : ℝ) ≤ ((L3298Cq i).toQ : ℝ) := by
  intro i
  have h : (L3298Lo i).toQ ≤ (L3298Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3298Hhi : ∀ i, ((L3298Cq i).toQ : ℝ) ≤ ((L3298Hi i).toQ : ℝ) := by
  intro i
  have h : (L3298Cq i).toQ ≤ (L3298Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3298Hwlo : ∀ i, ((L3298Cq i).toQ : ℝ) - ((L3298Lo i).toQ : ℝ) ≤ ((L3298Wq i).toQ : ℝ) := by
  intro i
  have h : (L3298Cq i).toQ - (L3298Lo i).toQ ≤ (L3298Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3298Hwhi : ∀ i, ((L3298Hi i).toQ : ℝ) - ((L3298Cq i).toQ : ℝ) ≤ ((L3298Wq i).toQ : ℝ) := by
  intro i
  have h : (L3298Hi i).toQ - (L3298Cq i).toQ ≤ (L3298Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3298Ctx : NLCtx L3298Cert :=
  mkCtx L3298Cert L3298Hlo L3298Hhi L3298Hwlo L3298Hwhi

/-- **The packed terminal accepts `L3298`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3298Term : pCheckTerm L3298W L3298Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3298TermPos : ∀ x ∈ L3298Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3298Ctx) L3298W_le L3298W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3298Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3298Shape pshapes_len)
    L3298Shape hpos hfoldPS L3298Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3298Bank {x : Fin 6 → ℝ} (hx : x ∈ L3298Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3298TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3299 -/

def L3299Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3299Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3299Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3299Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3299Cert : NLICert6 := mkRad2Cert L3299Lo L3299Hi L3299Cq L3299Wq

def L3299W : Fin 6 → PInt := rad2W L3299Cert

theorem L3299W_le : ∀ i, (L3299Cert.wq i).toQ ≤ (L3299W i).toQ := rad2W_le _

theorem L3299W_nonneg : ∀ i, 0 ≤ (L3299Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3299Wq i).toQ := by fin_cases i <;> norm_num [L3299Wq, QR.toQ]
  exact h

theorem L3299Shape : L3299Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3299Hlo : ∀ i, ((L3299Lo i).toQ : ℝ) ≤ ((L3299Cq i).toQ : ℝ) := by
  intro i
  have h : (L3299Lo i).toQ ≤ (L3299Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3299Hhi : ∀ i, ((L3299Cq i).toQ : ℝ) ≤ ((L3299Hi i).toQ : ℝ) := by
  intro i
  have h : (L3299Cq i).toQ ≤ (L3299Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3299Hwlo : ∀ i, ((L3299Cq i).toQ : ℝ) - ((L3299Lo i).toQ : ℝ) ≤ ((L3299Wq i).toQ : ℝ) := by
  intro i
  have h : (L3299Cq i).toQ - (L3299Lo i).toQ ≤ (L3299Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3299Hwhi : ∀ i, ((L3299Hi i).toQ : ℝ) - ((L3299Cq i).toQ : ℝ) ≤ ((L3299Wq i).toQ : ℝ) := by
  intro i
  have h : (L3299Hi i).toQ - (L3299Cq i).toQ ≤ (L3299Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3299Ctx : NLCtx L3299Cert :=
  mkCtx L3299Cert L3299Hlo L3299Hhi L3299Hwlo L3299Hwhi

/-- **The packed terminal accepts `L3299`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3299Term : pCheckTerm L3299W L3299Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3299TermPos : ∀ x ∈ L3299Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3299Ctx) L3299W_le L3299W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3299Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3299Shape pshapes_len)
    L3299Shape hpos hfoldPS L3299Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3299Bank {x : Fin 6 → ℝ} (hx : x ∈ L3299Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3299TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3300 -/

def L3300Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3300Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3300Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3300Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3300Cert : NLICert6 := mkRad2Cert L3300Lo L3300Hi L3300Cq L3300Wq

def L3300W : Fin 6 → PInt := rad2W L3300Cert

theorem L3300W_le : ∀ i, (L3300Cert.wq i).toQ ≤ (L3300W i).toQ := rad2W_le _

theorem L3300W_nonneg : ∀ i, 0 ≤ (L3300Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3300Wq i).toQ := by fin_cases i <;> norm_num [L3300Wq, QR.toQ]
  exact h

theorem L3300Shape : L3300Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3300Hlo : ∀ i, ((L3300Lo i).toQ : ℝ) ≤ ((L3300Cq i).toQ : ℝ) := by
  intro i
  have h : (L3300Lo i).toQ ≤ (L3300Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3300Hhi : ∀ i, ((L3300Cq i).toQ : ℝ) ≤ ((L3300Hi i).toQ : ℝ) := by
  intro i
  have h : (L3300Cq i).toQ ≤ (L3300Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3300Hwlo : ∀ i, ((L3300Cq i).toQ : ℝ) - ((L3300Lo i).toQ : ℝ) ≤ ((L3300Wq i).toQ : ℝ) := by
  intro i
  have h : (L3300Cq i).toQ - (L3300Lo i).toQ ≤ (L3300Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3300Hwhi : ∀ i, ((L3300Hi i).toQ : ℝ) - ((L3300Cq i).toQ : ℝ) ≤ ((L3300Wq i).toQ : ℝ) := by
  intro i
  have h : (L3300Hi i).toQ - (L3300Cq i).toQ ≤ (L3300Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3300Ctx : NLCtx L3300Cert :=
  mkCtx L3300Cert L3300Hlo L3300Hhi L3300Hwlo L3300Hwhi

/-- **The packed terminal accepts `L3300`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3300Term : pCheckTerm L3300W L3300Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3300TermPos : ∀ x ∈ L3300Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3300Ctx) L3300W_le L3300W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3300Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3300Shape pshapes_len)
    L3300Shape hpos hfoldPS L3300Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3300Bank {x : Fin 6 → ℝ} (hx : x ∈ L3300Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3300TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3301 -/

def L3301Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3301Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3301Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3301Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3301Cert : NLICert6 := mkRad2Cert L3301Lo L3301Hi L3301Cq L3301Wq

def L3301W : Fin 6 → PInt := rad2W L3301Cert

theorem L3301W_le : ∀ i, (L3301Cert.wq i).toQ ≤ (L3301W i).toQ := rad2W_le _

theorem L3301W_nonneg : ∀ i, 0 ≤ (L3301Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3301Wq i).toQ := by fin_cases i <;> norm_num [L3301Wq, QR.toQ]
  exact h

theorem L3301Shape : L3301Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3301Hlo : ∀ i, ((L3301Lo i).toQ : ℝ) ≤ ((L3301Cq i).toQ : ℝ) := by
  intro i
  have h : (L3301Lo i).toQ ≤ (L3301Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3301Hhi : ∀ i, ((L3301Cq i).toQ : ℝ) ≤ ((L3301Hi i).toQ : ℝ) := by
  intro i
  have h : (L3301Cq i).toQ ≤ (L3301Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3301Hwlo : ∀ i, ((L3301Cq i).toQ : ℝ) - ((L3301Lo i).toQ : ℝ) ≤ ((L3301Wq i).toQ : ℝ) := by
  intro i
  have h : (L3301Cq i).toQ - (L3301Lo i).toQ ≤ (L3301Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3301Hwhi : ∀ i, ((L3301Hi i).toQ : ℝ) - ((L3301Cq i).toQ : ℝ) ≤ ((L3301Wq i).toQ : ℝ) := by
  intro i
  have h : (L3301Hi i).toQ - (L3301Cq i).toQ ≤ (L3301Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3301Ctx : NLCtx L3301Cert :=
  mkCtx L3301Cert L3301Hlo L3301Hhi L3301Hwlo L3301Hwhi

/-- **The packed terminal accepts `L3301`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3301Term : pCheckTerm L3301W L3301Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3301TermPos : ∀ x ∈ L3301Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3301Ctx) L3301W_le L3301W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3301Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3301Shape pshapes_len)
    L3301Shape hpos hfoldPS L3301Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3301Bank {x : Fin 6 → ℝ} (hx : x ∈ L3301Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3301TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3302 -/

def L3302Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3302Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3302Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3302Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3302Cert : NLICert6 := mkRad2Cert L3302Lo L3302Hi L3302Cq L3302Wq

def L3302W : Fin 6 → PInt := rad2W L3302Cert

theorem L3302W_le : ∀ i, (L3302Cert.wq i).toQ ≤ (L3302W i).toQ := rad2W_le _

theorem L3302W_nonneg : ∀ i, 0 ≤ (L3302Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3302Wq i).toQ := by fin_cases i <;> norm_num [L3302Wq, QR.toQ]
  exact h

theorem L3302Shape : L3302Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3302Hlo : ∀ i, ((L3302Lo i).toQ : ℝ) ≤ ((L3302Cq i).toQ : ℝ) := by
  intro i
  have h : (L3302Lo i).toQ ≤ (L3302Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3302Hhi : ∀ i, ((L3302Cq i).toQ : ℝ) ≤ ((L3302Hi i).toQ : ℝ) := by
  intro i
  have h : (L3302Cq i).toQ ≤ (L3302Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3302Hwlo : ∀ i, ((L3302Cq i).toQ : ℝ) - ((L3302Lo i).toQ : ℝ) ≤ ((L3302Wq i).toQ : ℝ) := by
  intro i
  have h : (L3302Cq i).toQ - (L3302Lo i).toQ ≤ (L3302Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3302Hwhi : ∀ i, ((L3302Hi i).toQ : ℝ) - ((L3302Cq i).toQ : ℝ) ≤ ((L3302Wq i).toQ : ℝ) := by
  intro i
  have h : (L3302Hi i).toQ - (L3302Cq i).toQ ≤ (L3302Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3302Ctx : NLCtx L3302Cert :=
  mkCtx L3302Cert L3302Hlo L3302Hhi L3302Hwlo L3302Hwhi

/-- **The packed terminal accepts `L3302`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3302Term : pCheckTerm L3302W L3302Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3302TermPos : ∀ x ∈ L3302Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3302Ctx) L3302W_le L3302W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3302Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3302Shape pshapes_len)
    L3302Shape hpos hfoldPS L3302Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3302Bank {x : Fin 6 → ℝ} (hx : x ∈ L3302Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3302TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3303 -/

def L3303Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3303Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3303Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3303Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3303Cert : NLICert6 := mkRad2Cert L3303Lo L3303Hi L3303Cq L3303Wq

def L3303W : Fin 6 → PInt := rad2W L3303Cert

theorem L3303W_le : ∀ i, (L3303Cert.wq i).toQ ≤ (L3303W i).toQ := rad2W_le _

theorem L3303W_nonneg : ∀ i, 0 ≤ (L3303Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3303Wq i).toQ := by fin_cases i <;> norm_num [L3303Wq, QR.toQ]
  exact h

theorem L3303Shape : L3303Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3303Hlo : ∀ i, ((L3303Lo i).toQ : ℝ) ≤ ((L3303Cq i).toQ : ℝ) := by
  intro i
  have h : (L3303Lo i).toQ ≤ (L3303Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3303Hhi : ∀ i, ((L3303Cq i).toQ : ℝ) ≤ ((L3303Hi i).toQ : ℝ) := by
  intro i
  have h : (L3303Cq i).toQ ≤ (L3303Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3303Hwlo : ∀ i, ((L3303Cq i).toQ : ℝ) - ((L3303Lo i).toQ : ℝ) ≤ ((L3303Wq i).toQ : ℝ) := by
  intro i
  have h : (L3303Cq i).toQ - (L3303Lo i).toQ ≤ (L3303Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3303Hwhi : ∀ i, ((L3303Hi i).toQ : ℝ) - ((L3303Cq i).toQ : ℝ) ≤ ((L3303Wq i).toQ : ℝ) := by
  intro i
  have h : (L3303Hi i).toQ - (L3303Cq i).toQ ≤ (L3303Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3303Ctx : NLCtx L3303Cert :=
  mkCtx L3303Cert L3303Hlo L3303Hhi L3303Hwlo L3303Hwhi

/-- **The packed terminal accepts `L3303`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3303Term : pCheckTerm L3303W L3303Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3303TermPos : ∀ x ∈ L3303Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3303Ctx) L3303W_le L3303W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3303Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3303Shape pshapes_len)
    L3303Shape hpos hfoldPS L3303Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3303Bank {x : Fin 6 → ℝ} (hx : x ∈ L3303Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3303TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3304 -/

def L3304Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3304Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3304Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3304Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3304Cert : NLICert6 := mkRad2Cert L3304Lo L3304Hi L3304Cq L3304Wq

def L3304W : Fin 6 → PInt := rad2W L3304Cert

theorem L3304W_le : ∀ i, (L3304Cert.wq i).toQ ≤ (L3304W i).toQ := rad2W_le _

theorem L3304W_nonneg : ∀ i, 0 ≤ (L3304Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3304Wq i).toQ := by fin_cases i <;> norm_num [L3304Wq, QR.toQ]
  exact h

theorem L3304Shape : L3304Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3304Hlo : ∀ i, ((L3304Lo i).toQ : ℝ) ≤ ((L3304Cq i).toQ : ℝ) := by
  intro i
  have h : (L3304Lo i).toQ ≤ (L3304Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3304Hhi : ∀ i, ((L3304Cq i).toQ : ℝ) ≤ ((L3304Hi i).toQ : ℝ) := by
  intro i
  have h : (L3304Cq i).toQ ≤ (L3304Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3304Hwlo : ∀ i, ((L3304Cq i).toQ : ℝ) - ((L3304Lo i).toQ : ℝ) ≤ ((L3304Wq i).toQ : ℝ) := by
  intro i
  have h : (L3304Cq i).toQ - (L3304Lo i).toQ ≤ (L3304Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3304Hwhi : ∀ i, ((L3304Hi i).toQ : ℝ) - ((L3304Cq i).toQ : ℝ) ≤ ((L3304Wq i).toQ : ℝ) := by
  intro i
  have h : (L3304Hi i).toQ - (L3304Cq i).toQ ≤ (L3304Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3304Ctx : NLCtx L3304Cert :=
  mkCtx L3304Cert L3304Hlo L3304Hhi L3304Hwlo L3304Hwhi

/-- **The packed terminal accepts `L3304`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3304Term : pCheckTerm L3304W L3304Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3304TermPos : ∀ x ∈ L3304Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3304Ctx) L3304W_le L3304W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3304Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3304Shape pshapes_len)
    L3304Shape hpos hfoldPS L3304Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3304Bank {x : Fin 6 → ℝ} (hx : x ∈ L3304Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3304TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3305 -/

def L3305Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3305Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3305Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3305Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3305Cert : NLICert6 := mkRad2Cert L3305Lo L3305Hi L3305Cq L3305Wq

def L3305W : Fin 6 → PInt := rad2W L3305Cert

theorem L3305W_le : ∀ i, (L3305Cert.wq i).toQ ≤ (L3305W i).toQ := rad2W_le _

theorem L3305W_nonneg : ∀ i, 0 ≤ (L3305Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3305Wq i).toQ := by fin_cases i <;> norm_num [L3305Wq, QR.toQ]
  exact h

theorem L3305Shape : L3305Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3305Hlo : ∀ i, ((L3305Lo i).toQ : ℝ) ≤ ((L3305Cq i).toQ : ℝ) := by
  intro i
  have h : (L3305Lo i).toQ ≤ (L3305Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3305Hhi : ∀ i, ((L3305Cq i).toQ : ℝ) ≤ ((L3305Hi i).toQ : ℝ) := by
  intro i
  have h : (L3305Cq i).toQ ≤ (L3305Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3305Hwlo : ∀ i, ((L3305Cq i).toQ : ℝ) - ((L3305Lo i).toQ : ℝ) ≤ ((L3305Wq i).toQ : ℝ) := by
  intro i
  have h : (L3305Cq i).toQ - (L3305Lo i).toQ ≤ (L3305Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3305Hwhi : ∀ i, ((L3305Hi i).toQ : ℝ) - ((L3305Cq i).toQ : ℝ) ≤ ((L3305Wq i).toQ : ℝ) := by
  intro i
  have h : (L3305Hi i).toQ - (L3305Cq i).toQ ≤ (L3305Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3305Ctx : NLCtx L3305Cert :=
  mkCtx L3305Cert L3305Hlo L3305Hhi L3305Hwlo L3305Hwhi

/-- **The packed terminal accepts `L3305`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3305Term : pCheckTerm L3305W L3305Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3305TermPos : ∀ x ∈ L3305Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3305Ctx) L3305W_le L3305W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3305Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3305Shape pshapes_len)
    L3305Shape hpos hfoldPS L3305Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3305Bank {x : Fin 6 → ℝ} (hx : x ∈ L3305Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3305TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3306 -/

def L3306Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3306Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3306Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3306Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3306Cert : NLICert6 := mkRad2Cert L3306Lo L3306Hi L3306Cq L3306Wq

def L3306W : Fin 6 → PInt := rad2W L3306Cert

theorem L3306W_le : ∀ i, (L3306Cert.wq i).toQ ≤ (L3306W i).toQ := rad2W_le _

theorem L3306W_nonneg : ∀ i, 0 ≤ (L3306Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3306Wq i).toQ := by fin_cases i <;> norm_num [L3306Wq, QR.toQ]
  exact h

theorem L3306Shape : L3306Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3306Hlo : ∀ i, ((L3306Lo i).toQ : ℝ) ≤ ((L3306Cq i).toQ : ℝ) := by
  intro i
  have h : (L3306Lo i).toQ ≤ (L3306Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3306Hhi : ∀ i, ((L3306Cq i).toQ : ℝ) ≤ ((L3306Hi i).toQ : ℝ) := by
  intro i
  have h : (L3306Cq i).toQ ≤ (L3306Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3306Hwlo : ∀ i, ((L3306Cq i).toQ : ℝ) - ((L3306Lo i).toQ : ℝ) ≤ ((L3306Wq i).toQ : ℝ) := by
  intro i
  have h : (L3306Cq i).toQ - (L3306Lo i).toQ ≤ (L3306Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3306Hwhi : ∀ i, ((L3306Hi i).toQ : ℝ) - ((L3306Cq i).toQ : ℝ) ≤ ((L3306Wq i).toQ : ℝ) := by
  intro i
  have h : (L3306Hi i).toQ - (L3306Cq i).toQ ≤ (L3306Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3306Ctx : NLCtx L3306Cert :=
  mkCtx L3306Cert L3306Hlo L3306Hhi L3306Hwlo L3306Hwhi

/-- **The packed terminal accepts `L3306`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3306Term : pCheckTerm L3306W L3306Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3306TermPos : ∀ x ∈ L3306Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3306Ctx) L3306W_le L3306W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3306Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3306Shape pshapes_len)
    L3306Shape hpos hfoldPS L3306Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3306Bank {x : Fin 6 → ℝ} (hx : x ∈ L3306Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3306TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3307 -/

def L3307Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3307Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3307Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3307Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3307Cert : NLICert6 := mkRad2Cert L3307Lo L3307Hi L3307Cq L3307Wq

def L3307W : Fin 6 → PInt := rad2W L3307Cert

theorem L3307W_le : ∀ i, (L3307Cert.wq i).toQ ≤ (L3307W i).toQ := rad2W_le _

theorem L3307W_nonneg : ∀ i, 0 ≤ (L3307Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3307Wq i).toQ := by fin_cases i <;> norm_num [L3307Wq, QR.toQ]
  exact h

theorem L3307Shape : L3307Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3307Hlo : ∀ i, ((L3307Lo i).toQ : ℝ) ≤ ((L3307Cq i).toQ : ℝ) := by
  intro i
  have h : (L3307Lo i).toQ ≤ (L3307Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3307Hhi : ∀ i, ((L3307Cq i).toQ : ℝ) ≤ ((L3307Hi i).toQ : ℝ) := by
  intro i
  have h : (L3307Cq i).toQ ≤ (L3307Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3307Hwlo : ∀ i, ((L3307Cq i).toQ : ℝ) - ((L3307Lo i).toQ : ℝ) ≤ ((L3307Wq i).toQ : ℝ) := by
  intro i
  have h : (L3307Cq i).toQ - (L3307Lo i).toQ ≤ (L3307Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3307Hwhi : ∀ i, ((L3307Hi i).toQ : ℝ) - ((L3307Cq i).toQ : ℝ) ≤ ((L3307Wq i).toQ : ℝ) := by
  intro i
  have h : (L3307Hi i).toQ - (L3307Cq i).toQ ≤ (L3307Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3307Ctx : NLCtx L3307Cert :=
  mkCtx L3307Cert L3307Hlo L3307Hhi L3307Hwlo L3307Hwhi

/-- **The packed terminal accepts `L3307`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3307Term : pCheckTerm L3307W L3307Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3307TermPos : ∀ x ∈ L3307Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3307Ctx) L3307W_le L3307W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3307Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3307Shape pshapes_len)
    L3307Shape hpos hfoldPS L3307Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3307Bank {x : Fin 6 → ℝ} (hx : x ∈ L3307Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3307TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3308 -/

def L3308Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3308Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3308Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3308Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3308Cert : NLICert6 := mkRad2Cert L3308Lo L3308Hi L3308Cq L3308Wq

def L3308W : Fin 6 → PInt := rad2W L3308Cert

theorem L3308W_le : ∀ i, (L3308Cert.wq i).toQ ≤ (L3308W i).toQ := rad2W_le _

theorem L3308W_nonneg : ∀ i, 0 ≤ (L3308Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3308Wq i).toQ := by fin_cases i <;> norm_num [L3308Wq, QR.toQ]
  exact h

theorem L3308Shape : L3308Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3308Hlo : ∀ i, ((L3308Lo i).toQ : ℝ) ≤ ((L3308Cq i).toQ : ℝ) := by
  intro i
  have h : (L3308Lo i).toQ ≤ (L3308Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3308Hhi : ∀ i, ((L3308Cq i).toQ : ℝ) ≤ ((L3308Hi i).toQ : ℝ) := by
  intro i
  have h : (L3308Cq i).toQ ≤ (L3308Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3308Hwlo : ∀ i, ((L3308Cq i).toQ : ℝ) - ((L3308Lo i).toQ : ℝ) ≤ ((L3308Wq i).toQ : ℝ) := by
  intro i
  have h : (L3308Cq i).toQ - (L3308Lo i).toQ ≤ (L3308Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3308Hwhi : ∀ i, ((L3308Hi i).toQ : ℝ) - ((L3308Cq i).toQ : ℝ) ≤ ((L3308Wq i).toQ : ℝ) := by
  intro i
  have h : (L3308Hi i).toQ - (L3308Cq i).toQ ≤ (L3308Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3308Ctx : NLCtx L3308Cert :=
  mkCtx L3308Cert L3308Hlo L3308Hhi L3308Hwlo L3308Hwhi

/-- **The packed terminal accepts `L3308`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3308Term : pCheckTerm L3308W L3308Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3308TermPos : ∀ x ∈ L3308Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3308Ctx) L3308W_le L3308W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3308Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3308Shape pshapes_len)
    L3308Shape hpos hfoldPS L3308Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3308Bank {x : Fin 6 → ℝ} (hx : x ∈ L3308Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3308TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3309 -/

def L3309Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3309Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3309Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3309Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3309Cert : NLICert6 := mkRad2Cert L3309Lo L3309Hi L3309Cq L3309Wq

def L3309W : Fin 6 → PInt := rad2W L3309Cert

theorem L3309W_le : ∀ i, (L3309Cert.wq i).toQ ≤ (L3309W i).toQ := rad2W_le _

theorem L3309W_nonneg : ∀ i, 0 ≤ (L3309Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3309Wq i).toQ := by fin_cases i <;> norm_num [L3309Wq, QR.toQ]
  exact h

theorem L3309Shape : L3309Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3309Hlo : ∀ i, ((L3309Lo i).toQ : ℝ) ≤ ((L3309Cq i).toQ : ℝ) := by
  intro i
  have h : (L3309Lo i).toQ ≤ (L3309Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3309Hhi : ∀ i, ((L3309Cq i).toQ : ℝ) ≤ ((L3309Hi i).toQ : ℝ) := by
  intro i
  have h : (L3309Cq i).toQ ≤ (L3309Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3309Hwlo : ∀ i, ((L3309Cq i).toQ : ℝ) - ((L3309Lo i).toQ : ℝ) ≤ ((L3309Wq i).toQ : ℝ) := by
  intro i
  have h : (L3309Cq i).toQ - (L3309Lo i).toQ ≤ (L3309Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3309Hwhi : ∀ i, ((L3309Hi i).toQ : ℝ) - ((L3309Cq i).toQ : ℝ) ≤ ((L3309Wq i).toQ : ℝ) := by
  intro i
  have h : (L3309Hi i).toQ - (L3309Cq i).toQ ≤ (L3309Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3309Ctx : NLCtx L3309Cert :=
  mkCtx L3309Cert L3309Hlo L3309Hhi L3309Hwlo L3309Hwhi

/-- **The packed terminal accepts `L3309`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3309Term : pCheckTerm L3309W L3309Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3309TermPos : ∀ x ∈ L3309Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3309Ctx) L3309W_le L3309W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3309Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3309Shape pshapes_len)
    L3309Shape hpos hfoldPS L3309Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3309Bank {x : Fin 6 → ℝ} (hx : x ∈ L3309Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3309TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3310 -/

def L3310Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3310Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3310Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3310Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3310Cert : NLICert6 := mkRad2Cert L3310Lo L3310Hi L3310Cq L3310Wq

def L3310W : Fin 6 → PInt := rad2W L3310Cert

theorem L3310W_le : ∀ i, (L3310Cert.wq i).toQ ≤ (L3310W i).toQ := rad2W_le _

theorem L3310W_nonneg : ∀ i, 0 ≤ (L3310Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3310Wq i).toQ := by fin_cases i <;> norm_num [L3310Wq, QR.toQ]
  exact h

theorem L3310Shape : L3310Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3310Hlo : ∀ i, ((L3310Lo i).toQ : ℝ) ≤ ((L3310Cq i).toQ : ℝ) := by
  intro i
  have h : (L3310Lo i).toQ ≤ (L3310Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3310Hhi : ∀ i, ((L3310Cq i).toQ : ℝ) ≤ ((L3310Hi i).toQ : ℝ) := by
  intro i
  have h : (L3310Cq i).toQ ≤ (L3310Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3310Hwlo : ∀ i, ((L3310Cq i).toQ : ℝ) - ((L3310Lo i).toQ : ℝ) ≤ ((L3310Wq i).toQ : ℝ) := by
  intro i
  have h : (L3310Cq i).toQ - (L3310Lo i).toQ ≤ (L3310Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3310Hwhi : ∀ i, ((L3310Hi i).toQ : ℝ) - ((L3310Cq i).toQ : ℝ) ≤ ((L3310Wq i).toQ : ℝ) := by
  intro i
  have h : (L3310Hi i).toQ - (L3310Cq i).toQ ≤ (L3310Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3310Ctx : NLCtx L3310Cert :=
  mkCtx L3310Cert L3310Hlo L3310Hhi L3310Hwlo L3310Hwhi

/-- **The packed terminal accepts `L3310`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3310Term : pCheckTerm L3310W L3310Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3310TermPos : ∀ x ∈ L3310Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3310Ctx) L3310W_le L3310W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3310Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3310Shape pshapes_len)
    L3310Shape hpos hfoldPS L3310Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3310Bank {x : Fin 6 → ℝ} (hx : x ∈ L3310Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3310TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3311 -/

def L3311Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3311Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3311Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(42897 : Int), 19999⟩]
def L3311Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3311Cert : NLICert6 := mkRad2Cert L3311Lo L3311Hi L3311Cq L3311Wq

def L3311W : Fin 6 → PInt := rad2W L3311Cert

theorem L3311W_le : ∀ i, (L3311Cert.wq i).toQ ≤ (L3311W i).toQ := rad2W_le _

theorem L3311W_nonneg : ∀ i, 0 ≤ (L3311Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3311Wq i).toQ := by fin_cases i <;> norm_num [L3311Wq, QR.toQ]
  exact h

theorem L3311Shape : L3311Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3311Hlo : ∀ i, ((L3311Lo i).toQ : ℝ) ≤ ((L3311Cq i).toQ : ℝ) := by
  intro i
  have h : (L3311Lo i).toQ ≤ (L3311Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3311Hhi : ∀ i, ((L3311Cq i).toQ : ℝ) ≤ ((L3311Hi i).toQ : ℝ) := by
  intro i
  have h : (L3311Cq i).toQ ≤ (L3311Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3311Hwlo : ∀ i, ((L3311Cq i).toQ : ℝ) - ((L3311Lo i).toQ : ℝ) ≤ ((L3311Wq i).toQ : ℝ) := by
  intro i
  have h : (L3311Cq i).toQ - (L3311Lo i).toQ ≤ (L3311Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3311Hwhi : ∀ i, ((L3311Hi i).toQ : ℝ) - ((L3311Cq i).toQ : ℝ) ≤ ((L3311Wq i).toQ : ℝ) := by
  intro i
  have h : (L3311Hi i).toQ - (L3311Cq i).toQ ≤ (L3311Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3311Ctx : NLCtx L3311Cert :=
  mkCtx L3311Cert L3311Hlo L3311Hhi L3311Hwlo L3311Hwhi

/-- **The packed terminal accepts `L3311`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3311Term : pCheckTerm L3311W L3311Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3311TermPos : ∀ x ∈ L3311Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3311Ctx) L3311W_le L3311W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3311Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3311Shape pshapes_len)
    L3311Shape hpos hfoldPS L3311Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3311Bank {x : Fin 6 → ℝ} (hx : x ∈ L3311Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3311TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
