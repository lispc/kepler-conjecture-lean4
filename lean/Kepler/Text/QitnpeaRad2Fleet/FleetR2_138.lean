/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_138 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2208 -/

def L2208Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2208Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2208Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2208Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2208Cert : NLICert6 := mkRad2Cert L2208Lo L2208Hi L2208Cq L2208Wq

def L2208W : Fin 6 → PInt := rad2W L2208Cert

theorem L2208W_le : ∀ i, (L2208Cert.wq i).toQ ≤ (L2208W i).toQ := rad2W_le _

theorem L2208W_nonneg : ∀ i, 0 ≤ (L2208Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2208Wq i).toQ := by fin_cases i <;> norm_num [L2208Wq, QR.toQ]
  exact h

theorem L2208Shape : L2208Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2208Hlo : ∀ i, ((L2208Lo i).toQ : ℝ) ≤ ((L2208Cq i).toQ : ℝ) := by
  intro i
  have h : (L2208Lo i).toQ ≤ (L2208Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2208Hhi : ∀ i, ((L2208Cq i).toQ : ℝ) ≤ ((L2208Hi i).toQ : ℝ) := by
  intro i
  have h : (L2208Cq i).toQ ≤ (L2208Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2208Hwlo : ∀ i, ((L2208Cq i).toQ : ℝ) - ((L2208Lo i).toQ : ℝ) ≤ ((L2208Wq i).toQ : ℝ) := by
  intro i
  have h : (L2208Cq i).toQ - (L2208Lo i).toQ ≤ (L2208Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2208Hwhi : ∀ i, ((L2208Hi i).toQ : ℝ) - ((L2208Cq i).toQ : ℝ) ≤ ((L2208Wq i).toQ : ℝ) := by
  intro i
  have h : (L2208Hi i).toQ - (L2208Cq i).toQ ≤ (L2208Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2208Ctx : NLCtx L2208Cert :=
  mkCtx L2208Cert L2208Hlo L2208Hhi L2208Hwlo L2208Hwhi

/-- **The packed terminal accepts `L2208`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2208Term : pCheckTerm L2208W L2208Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2208TermPos : ∀ x ∈ L2208Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2208Ctx) L2208W_le L2208W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2208Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2208Shape pshapes_len)
    L2208Shape hpos hfoldPS L2208Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2208Bank {x : Fin 6 → ℝ} (hx : x ∈ L2208Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2208TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2209 -/

def L2209Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2209Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2209Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2209Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2209Cert : NLICert6 := mkRad2Cert L2209Lo L2209Hi L2209Cq L2209Wq

def L2209W : Fin 6 → PInt := rad2W L2209Cert

theorem L2209W_le : ∀ i, (L2209Cert.wq i).toQ ≤ (L2209W i).toQ := rad2W_le _

theorem L2209W_nonneg : ∀ i, 0 ≤ (L2209Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2209Wq i).toQ := by fin_cases i <;> norm_num [L2209Wq, QR.toQ]
  exact h

theorem L2209Shape : L2209Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2209Hlo : ∀ i, ((L2209Lo i).toQ : ℝ) ≤ ((L2209Cq i).toQ : ℝ) := by
  intro i
  have h : (L2209Lo i).toQ ≤ (L2209Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2209Hhi : ∀ i, ((L2209Cq i).toQ : ℝ) ≤ ((L2209Hi i).toQ : ℝ) := by
  intro i
  have h : (L2209Cq i).toQ ≤ (L2209Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2209Hwlo : ∀ i, ((L2209Cq i).toQ : ℝ) - ((L2209Lo i).toQ : ℝ) ≤ ((L2209Wq i).toQ : ℝ) := by
  intro i
  have h : (L2209Cq i).toQ - (L2209Lo i).toQ ≤ (L2209Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2209Hwhi : ∀ i, ((L2209Hi i).toQ : ℝ) - ((L2209Cq i).toQ : ℝ) ≤ ((L2209Wq i).toQ : ℝ) := by
  intro i
  have h : (L2209Hi i).toQ - (L2209Cq i).toQ ≤ (L2209Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2209Ctx : NLCtx L2209Cert :=
  mkCtx L2209Cert L2209Hlo L2209Hhi L2209Hwlo L2209Hwhi

/-- **The packed terminal accepts `L2209`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2209Term : pCheckTerm L2209W L2209Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2209TermPos : ∀ x ∈ L2209Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2209Ctx) L2209W_le L2209W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2209Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2209Shape pshapes_len)
    L2209Shape hpos hfoldPS L2209Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2209Bank {x : Fin 6 → ℝ} (hx : x ∈ L2209Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2209TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2210 -/

def L2210Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2210Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L2210Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2210Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2210Cert : NLICert6 := mkRad2Cert L2210Lo L2210Hi L2210Cq L2210Wq

def L2210W : Fin 6 → PInt := rad2W L2210Cert

theorem L2210W_le : ∀ i, (L2210Cert.wq i).toQ ≤ (L2210W i).toQ := rad2W_le _

theorem L2210W_nonneg : ∀ i, 0 ≤ (L2210Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2210Wq i).toQ := by fin_cases i <;> norm_num [L2210Wq, QR.toQ]
  exact h

theorem L2210Shape : L2210Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2210Hlo : ∀ i, ((L2210Lo i).toQ : ℝ) ≤ ((L2210Cq i).toQ : ℝ) := by
  intro i
  have h : (L2210Lo i).toQ ≤ (L2210Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2210Hhi : ∀ i, ((L2210Cq i).toQ : ℝ) ≤ ((L2210Hi i).toQ : ℝ) := by
  intro i
  have h : (L2210Cq i).toQ ≤ (L2210Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2210Hwlo : ∀ i, ((L2210Cq i).toQ : ℝ) - ((L2210Lo i).toQ : ℝ) ≤ ((L2210Wq i).toQ : ℝ) := by
  intro i
  have h : (L2210Cq i).toQ - (L2210Lo i).toQ ≤ (L2210Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2210Hwhi : ∀ i, ((L2210Hi i).toQ : ℝ) - ((L2210Cq i).toQ : ℝ) ≤ ((L2210Wq i).toQ : ℝ) := by
  intro i
  have h : (L2210Hi i).toQ - (L2210Cq i).toQ ≤ (L2210Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2210Ctx : NLCtx L2210Cert :=
  mkCtx L2210Cert L2210Hlo L2210Hhi L2210Hwlo L2210Hwhi

/-- **The packed terminal accepts `L2210`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2210Term : pCheckTerm L2210W L2210Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2210TermPos : ∀ x ∈ L2210Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2210Ctx) L2210W_le L2210W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2210Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2210Shape pshapes_len)
    L2210Shape hpos hfoldPS L2210Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2210Bank {x : Fin 6 → ℝ} (hx : x ∈ L2210Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2210TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2211 -/

def L2211Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2211Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2211Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2211Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2211Cert : NLICert6 := mkRad2Cert L2211Lo L2211Hi L2211Cq L2211Wq

def L2211W : Fin 6 → PInt := rad2W L2211Cert

theorem L2211W_le : ∀ i, (L2211Cert.wq i).toQ ≤ (L2211W i).toQ := rad2W_le _

theorem L2211W_nonneg : ∀ i, 0 ≤ (L2211Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2211Wq i).toQ := by fin_cases i <;> norm_num [L2211Wq, QR.toQ]
  exact h

theorem L2211Shape : L2211Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2211Hlo : ∀ i, ((L2211Lo i).toQ : ℝ) ≤ ((L2211Cq i).toQ : ℝ) := by
  intro i
  have h : (L2211Lo i).toQ ≤ (L2211Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2211Hhi : ∀ i, ((L2211Cq i).toQ : ℝ) ≤ ((L2211Hi i).toQ : ℝ) := by
  intro i
  have h : (L2211Cq i).toQ ≤ (L2211Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2211Hwlo : ∀ i, ((L2211Cq i).toQ : ℝ) - ((L2211Lo i).toQ : ℝ) ≤ ((L2211Wq i).toQ : ℝ) := by
  intro i
  have h : (L2211Cq i).toQ - (L2211Lo i).toQ ≤ (L2211Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2211Hwhi : ∀ i, ((L2211Hi i).toQ : ℝ) - ((L2211Cq i).toQ : ℝ) ≤ ((L2211Wq i).toQ : ℝ) := by
  intro i
  have h : (L2211Hi i).toQ - (L2211Cq i).toQ ≤ (L2211Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2211Ctx : NLCtx L2211Cert :=
  mkCtx L2211Cert L2211Hlo L2211Hhi L2211Hwlo L2211Hwhi

/-- **The packed terminal accepts `L2211`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2211Term : pCheckTerm L2211W L2211Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2211TermPos : ∀ x ∈ L2211Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2211Ctx) L2211W_le L2211W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2211Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2211Shape pshapes_len)
    L2211Shape hpos hfoldPS L2211Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2211Bank {x : Fin 6 → ℝ} (hx : x ∈ L2211Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2211TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2212 -/

def L2212Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2212Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2212Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2212Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2212Cert : NLICert6 := mkRad2Cert L2212Lo L2212Hi L2212Cq L2212Wq

def L2212W : Fin 6 → PInt := rad2W L2212Cert

theorem L2212W_le : ∀ i, (L2212Cert.wq i).toQ ≤ (L2212W i).toQ := rad2W_le _

theorem L2212W_nonneg : ∀ i, 0 ≤ (L2212Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2212Wq i).toQ := by fin_cases i <;> norm_num [L2212Wq, QR.toQ]
  exact h

theorem L2212Shape : L2212Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2212Hlo : ∀ i, ((L2212Lo i).toQ : ℝ) ≤ ((L2212Cq i).toQ : ℝ) := by
  intro i
  have h : (L2212Lo i).toQ ≤ (L2212Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2212Hhi : ∀ i, ((L2212Cq i).toQ : ℝ) ≤ ((L2212Hi i).toQ : ℝ) := by
  intro i
  have h : (L2212Cq i).toQ ≤ (L2212Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2212Hwlo : ∀ i, ((L2212Cq i).toQ : ℝ) - ((L2212Lo i).toQ : ℝ) ≤ ((L2212Wq i).toQ : ℝ) := by
  intro i
  have h : (L2212Cq i).toQ - (L2212Lo i).toQ ≤ (L2212Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2212Hwhi : ∀ i, ((L2212Hi i).toQ : ℝ) - ((L2212Cq i).toQ : ℝ) ≤ ((L2212Wq i).toQ : ℝ) := by
  intro i
  have h : (L2212Hi i).toQ - (L2212Cq i).toQ ≤ (L2212Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2212Ctx : NLCtx L2212Cert :=
  mkCtx L2212Cert L2212Hlo L2212Hhi L2212Hwlo L2212Hwhi

/-- **The packed terminal accepts `L2212`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2212Term : pCheckTerm L2212W L2212Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2212TermPos : ∀ x ∈ L2212Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2212Ctx) L2212W_le L2212W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2212Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2212Shape pshapes_len)
    L2212Shape hpos hfoldPS L2212Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2212Bank {x : Fin 6 → ℝ} (hx : x ∈ L2212Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2212TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2213 -/

def L2213Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2213Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2213Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2213Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2213Cert : NLICert6 := mkRad2Cert L2213Lo L2213Hi L2213Cq L2213Wq

def L2213W : Fin 6 → PInt := rad2W L2213Cert

theorem L2213W_le : ∀ i, (L2213Cert.wq i).toQ ≤ (L2213W i).toQ := rad2W_le _

theorem L2213W_nonneg : ∀ i, 0 ≤ (L2213Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2213Wq i).toQ := by fin_cases i <;> norm_num [L2213Wq, QR.toQ]
  exact h

theorem L2213Shape : L2213Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2213Hlo : ∀ i, ((L2213Lo i).toQ : ℝ) ≤ ((L2213Cq i).toQ : ℝ) := by
  intro i
  have h : (L2213Lo i).toQ ≤ (L2213Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2213Hhi : ∀ i, ((L2213Cq i).toQ : ℝ) ≤ ((L2213Hi i).toQ : ℝ) := by
  intro i
  have h : (L2213Cq i).toQ ≤ (L2213Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2213Hwlo : ∀ i, ((L2213Cq i).toQ : ℝ) - ((L2213Lo i).toQ : ℝ) ≤ ((L2213Wq i).toQ : ℝ) := by
  intro i
  have h : (L2213Cq i).toQ - (L2213Lo i).toQ ≤ (L2213Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2213Hwhi : ∀ i, ((L2213Hi i).toQ : ℝ) - ((L2213Cq i).toQ : ℝ) ≤ ((L2213Wq i).toQ : ℝ) := by
  intro i
  have h : (L2213Hi i).toQ - (L2213Cq i).toQ ≤ (L2213Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2213Ctx : NLCtx L2213Cert :=
  mkCtx L2213Cert L2213Hlo L2213Hhi L2213Hwlo L2213Hwhi

/-- **The packed terminal accepts `L2213`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2213Term : pCheckTerm L2213W L2213Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2213TermPos : ∀ x ∈ L2213Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2213Ctx) L2213W_le L2213W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2213Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2213Shape pshapes_len)
    L2213Shape hpos hfoldPS L2213Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2213Bank {x : Fin 6 → ℝ} (hx : x ∈ L2213Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2213TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2214 -/

def L2214Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2214Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L2214Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2214Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2214Cert : NLICert6 := mkRad2Cert L2214Lo L2214Hi L2214Cq L2214Wq

def L2214W : Fin 6 → PInt := rad2W L2214Cert

theorem L2214W_le : ∀ i, (L2214Cert.wq i).toQ ≤ (L2214W i).toQ := rad2W_le _

theorem L2214W_nonneg : ∀ i, 0 ≤ (L2214Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2214Wq i).toQ := by fin_cases i <;> norm_num [L2214Wq, QR.toQ]
  exact h

theorem L2214Shape : L2214Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2214Hlo : ∀ i, ((L2214Lo i).toQ : ℝ) ≤ ((L2214Cq i).toQ : ℝ) := by
  intro i
  have h : (L2214Lo i).toQ ≤ (L2214Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2214Hhi : ∀ i, ((L2214Cq i).toQ : ℝ) ≤ ((L2214Hi i).toQ : ℝ) := by
  intro i
  have h : (L2214Cq i).toQ ≤ (L2214Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2214Hwlo : ∀ i, ((L2214Cq i).toQ : ℝ) - ((L2214Lo i).toQ : ℝ) ≤ ((L2214Wq i).toQ : ℝ) := by
  intro i
  have h : (L2214Cq i).toQ - (L2214Lo i).toQ ≤ (L2214Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2214Hwhi : ∀ i, ((L2214Hi i).toQ : ℝ) - ((L2214Cq i).toQ : ℝ) ≤ ((L2214Wq i).toQ : ℝ) := by
  intro i
  have h : (L2214Hi i).toQ - (L2214Cq i).toQ ≤ (L2214Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2214Ctx : NLCtx L2214Cert :=
  mkCtx L2214Cert L2214Hlo L2214Hhi L2214Hwlo L2214Hwhi

/-- **The packed terminal accepts `L2214`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2214Term : pCheckTerm L2214W L2214Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2214TermPos : ∀ x ∈ L2214Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2214Ctx) L2214W_le L2214W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2214Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2214Shape pshapes_len)
    L2214Shape hpos hfoldPS L2214Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2214Bank {x : Fin 6 → ℝ} (hx : x ∈ L2214Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2214TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2215 -/

def L2215Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2215Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2215Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2215Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2215Cert : NLICert6 := mkRad2Cert L2215Lo L2215Hi L2215Cq L2215Wq

def L2215W : Fin 6 → PInt := rad2W L2215Cert

theorem L2215W_le : ∀ i, (L2215Cert.wq i).toQ ≤ (L2215W i).toQ := rad2W_le _

theorem L2215W_nonneg : ∀ i, 0 ≤ (L2215Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2215Wq i).toQ := by fin_cases i <;> norm_num [L2215Wq, QR.toQ]
  exact h

theorem L2215Shape : L2215Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2215Hlo : ∀ i, ((L2215Lo i).toQ : ℝ) ≤ ((L2215Cq i).toQ : ℝ) := by
  intro i
  have h : (L2215Lo i).toQ ≤ (L2215Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2215Hhi : ∀ i, ((L2215Cq i).toQ : ℝ) ≤ ((L2215Hi i).toQ : ℝ) := by
  intro i
  have h : (L2215Cq i).toQ ≤ (L2215Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2215Hwlo : ∀ i, ((L2215Cq i).toQ : ℝ) - ((L2215Lo i).toQ : ℝ) ≤ ((L2215Wq i).toQ : ℝ) := by
  intro i
  have h : (L2215Cq i).toQ - (L2215Lo i).toQ ≤ (L2215Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2215Hwhi : ∀ i, ((L2215Hi i).toQ : ℝ) - ((L2215Cq i).toQ : ℝ) ≤ ((L2215Wq i).toQ : ℝ) := by
  intro i
  have h : (L2215Hi i).toQ - (L2215Cq i).toQ ≤ (L2215Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2215Ctx : NLCtx L2215Cert :=
  mkCtx L2215Cert L2215Hlo L2215Hhi L2215Hwlo L2215Hwhi

/-- **The packed terminal accepts `L2215`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2215Term : pCheckTerm L2215W L2215Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2215TermPos : ∀ x ∈ L2215Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2215Ctx) L2215W_le L2215W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2215Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2215Shape pshapes_len)
    L2215Shape hpos hfoldPS L2215Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2215Bank {x : Fin 6 → ℝ} (hx : x ∈ L2215Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2215TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2216 -/

def L2216Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2216Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2216Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2216Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2216Cert : NLICert6 := mkRad2Cert L2216Lo L2216Hi L2216Cq L2216Wq

def L2216W : Fin 6 → PInt := rad2W L2216Cert

theorem L2216W_le : ∀ i, (L2216Cert.wq i).toQ ≤ (L2216W i).toQ := rad2W_le _

theorem L2216W_nonneg : ∀ i, 0 ≤ (L2216Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2216Wq i).toQ := by fin_cases i <;> norm_num [L2216Wq, QR.toQ]
  exact h

theorem L2216Shape : L2216Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2216Hlo : ∀ i, ((L2216Lo i).toQ : ℝ) ≤ ((L2216Cq i).toQ : ℝ) := by
  intro i
  have h : (L2216Lo i).toQ ≤ (L2216Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2216Hhi : ∀ i, ((L2216Cq i).toQ : ℝ) ≤ ((L2216Hi i).toQ : ℝ) := by
  intro i
  have h : (L2216Cq i).toQ ≤ (L2216Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2216Hwlo : ∀ i, ((L2216Cq i).toQ : ℝ) - ((L2216Lo i).toQ : ℝ) ≤ ((L2216Wq i).toQ : ℝ) := by
  intro i
  have h : (L2216Cq i).toQ - (L2216Lo i).toQ ≤ (L2216Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2216Hwhi : ∀ i, ((L2216Hi i).toQ : ℝ) - ((L2216Cq i).toQ : ℝ) ≤ ((L2216Wq i).toQ : ℝ) := by
  intro i
  have h : (L2216Hi i).toQ - (L2216Cq i).toQ ≤ (L2216Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2216Ctx : NLCtx L2216Cert :=
  mkCtx L2216Cert L2216Hlo L2216Hhi L2216Hwlo L2216Hwhi

/-- **The packed terminal accepts `L2216`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2216Term : pCheckTerm L2216W L2216Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2216TermPos : ∀ x ∈ L2216Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2216Ctx) L2216W_le L2216W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2216Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2216Shape pshapes_len)
    L2216Shape hpos hfoldPS L2216Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2216Bank {x : Fin 6 → ℝ} (hx : x ∈ L2216Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2216TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2217 -/

def L2217Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2217Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2217Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2217Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2217Cert : NLICert6 := mkRad2Cert L2217Lo L2217Hi L2217Cq L2217Wq

def L2217W : Fin 6 → PInt := rad2W L2217Cert

theorem L2217W_le : ∀ i, (L2217Cert.wq i).toQ ≤ (L2217W i).toQ := rad2W_le _

theorem L2217W_nonneg : ∀ i, 0 ≤ (L2217Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2217Wq i).toQ := by fin_cases i <;> norm_num [L2217Wq, QR.toQ]
  exact h

theorem L2217Shape : L2217Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2217Hlo : ∀ i, ((L2217Lo i).toQ : ℝ) ≤ ((L2217Cq i).toQ : ℝ) := by
  intro i
  have h : (L2217Lo i).toQ ≤ (L2217Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2217Hhi : ∀ i, ((L2217Cq i).toQ : ℝ) ≤ ((L2217Hi i).toQ : ℝ) := by
  intro i
  have h : (L2217Cq i).toQ ≤ (L2217Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2217Hwlo : ∀ i, ((L2217Cq i).toQ : ℝ) - ((L2217Lo i).toQ : ℝ) ≤ ((L2217Wq i).toQ : ℝ) := by
  intro i
  have h : (L2217Cq i).toQ - (L2217Lo i).toQ ≤ (L2217Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2217Hwhi : ∀ i, ((L2217Hi i).toQ : ℝ) - ((L2217Cq i).toQ : ℝ) ≤ ((L2217Wq i).toQ : ℝ) := by
  intro i
  have h : (L2217Hi i).toQ - (L2217Cq i).toQ ≤ (L2217Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2217Ctx : NLCtx L2217Cert :=
  mkCtx L2217Cert L2217Hlo L2217Hhi L2217Hwlo L2217Hwhi

/-- **The packed terminal accepts `L2217`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2217Term : pCheckTerm L2217W L2217Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2217TermPos : ∀ x ∈ L2217Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2217Ctx) L2217W_le L2217W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2217Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2217Shape pshapes_len)
    L2217Shape hpos hfoldPS L2217Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2217Bank {x : Fin 6 → ℝ} (hx : x ∈ L2217Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2217TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2218 -/

def L2218Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2218Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2218Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2218Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2218Cert : NLICert6 := mkRad2Cert L2218Lo L2218Hi L2218Cq L2218Wq

def L2218W : Fin 6 → PInt := rad2W L2218Cert

theorem L2218W_le : ∀ i, (L2218Cert.wq i).toQ ≤ (L2218W i).toQ := rad2W_le _

theorem L2218W_nonneg : ∀ i, 0 ≤ (L2218Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2218Wq i).toQ := by fin_cases i <;> norm_num [L2218Wq, QR.toQ]
  exact h

theorem L2218Shape : L2218Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2218Hlo : ∀ i, ((L2218Lo i).toQ : ℝ) ≤ ((L2218Cq i).toQ : ℝ) := by
  intro i
  have h : (L2218Lo i).toQ ≤ (L2218Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2218Hhi : ∀ i, ((L2218Cq i).toQ : ℝ) ≤ ((L2218Hi i).toQ : ℝ) := by
  intro i
  have h : (L2218Cq i).toQ ≤ (L2218Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2218Hwlo : ∀ i, ((L2218Cq i).toQ : ℝ) - ((L2218Lo i).toQ : ℝ) ≤ ((L2218Wq i).toQ : ℝ) := by
  intro i
  have h : (L2218Cq i).toQ - (L2218Lo i).toQ ≤ (L2218Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2218Hwhi : ∀ i, ((L2218Hi i).toQ : ℝ) - ((L2218Cq i).toQ : ℝ) ≤ ((L2218Wq i).toQ : ℝ) := by
  intro i
  have h : (L2218Hi i).toQ - (L2218Cq i).toQ ≤ (L2218Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2218Ctx : NLCtx L2218Cert :=
  mkCtx L2218Cert L2218Hlo L2218Hhi L2218Hwlo L2218Hwhi

/-- **The packed terminal accepts `L2218`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2218Term : pCheckTerm L2218W L2218Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2218TermPos : ∀ x ∈ L2218Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2218Ctx) L2218W_le L2218W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2218Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2218Shape pshapes_len)
    L2218Shape hpos hfoldPS L2218Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2218Bank {x : Fin 6 → ℝ} (hx : x ∈ L2218Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2218TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2219 -/

def L2219Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2219Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L2219Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2219Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2219Cert : NLICert6 := mkRad2Cert L2219Lo L2219Hi L2219Cq L2219Wq

def L2219W : Fin 6 → PInt := rad2W L2219Cert

theorem L2219W_le : ∀ i, (L2219Cert.wq i).toQ ≤ (L2219W i).toQ := rad2W_le _

theorem L2219W_nonneg : ∀ i, 0 ≤ (L2219Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2219Wq i).toQ := by fin_cases i <;> norm_num [L2219Wq, QR.toQ]
  exact h

theorem L2219Shape : L2219Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2219Hlo : ∀ i, ((L2219Lo i).toQ : ℝ) ≤ ((L2219Cq i).toQ : ℝ) := by
  intro i
  have h : (L2219Lo i).toQ ≤ (L2219Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2219Hhi : ∀ i, ((L2219Cq i).toQ : ℝ) ≤ ((L2219Hi i).toQ : ℝ) := by
  intro i
  have h : (L2219Cq i).toQ ≤ (L2219Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2219Hwlo : ∀ i, ((L2219Cq i).toQ : ℝ) - ((L2219Lo i).toQ : ℝ) ≤ ((L2219Wq i).toQ : ℝ) := by
  intro i
  have h : (L2219Cq i).toQ - (L2219Lo i).toQ ≤ (L2219Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2219Hwhi : ∀ i, ((L2219Hi i).toQ : ℝ) - ((L2219Cq i).toQ : ℝ) ≤ ((L2219Wq i).toQ : ℝ) := by
  intro i
  have h : (L2219Hi i).toQ - (L2219Cq i).toQ ≤ (L2219Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2219Ctx : NLCtx L2219Cert :=
  mkCtx L2219Cert L2219Hlo L2219Hhi L2219Hwlo L2219Hwhi

/-- **The packed terminal accepts `L2219`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2219Term : pCheckTerm L2219W L2219Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2219TermPos : ∀ x ∈ L2219Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2219Ctx) L2219W_le L2219W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2219Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2219Shape pshapes_len)
    L2219Shape hpos hfoldPS L2219Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2219Bank {x : Fin 6 → ℝ} (hx : x ∈ L2219Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2219TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2220 -/

def L2220Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2220Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2220Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2220Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2220Cert : NLICert6 := mkRad2Cert L2220Lo L2220Hi L2220Cq L2220Wq

def L2220W : Fin 6 → PInt := rad2W L2220Cert

theorem L2220W_le : ∀ i, (L2220Cert.wq i).toQ ≤ (L2220W i).toQ := rad2W_le _

theorem L2220W_nonneg : ∀ i, 0 ≤ (L2220Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2220Wq i).toQ := by fin_cases i <;> norm_num [L2220Wq, QR.toQ]
  exact h

theorem L2220Shape : L2220Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2220Hlo : ∀ i, ((L2220Lo i).toQ : ℝ) ≤ ((L2220Cq i).toQ : ℝ) := by
  intro i
  have h : (L2220Lo i).toQ ≤ (L2220Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2220Hhi : ∀ i, ((L2220Cq i).toQ : ℝ) ≤ ((L2220Hi i).toQ : ℝ) := by
  intro i
  have h : (L2220Cq i).toQ ≤ (L2220Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2220Hwlo : ∀ i, ((L2220Cq i).toQ : ℝ) - ((L2220Lo i).toQ : ℝ) ≤ ((L2220Wq i).toQ : ℝ) := by
  intro i
  have h : (L2220Cq i).toQ - (L2220Lo i).toQ ≤ (L2220Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2220Hwhi : ∀ i, ((L2220Hi i).toQ : ℝ) - ((L2220Cq i).toQ : ℝ) ≤ ((L2220Wq i).toQ : ℝ) := by
  intro i
  have h : (L2220Hi i).toQ - (L2220Cq i).toQ ≤ (L2220Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2220Ctx : NLCtx L2220Cert :=
  mkCtx L2220Cert L2220Hlo L2220Hhi L2220Hwlo L2220Hwhi

/-- **The packed terminal accepts `L2220`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2220Term : pCheckTerm L2220W L2220Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2220TermPos : ∀ x ∈ L2220Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2220Ctx) L2220W_le L2220W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2220Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2220Shape pshapes_len)
    L2220Shape hpos hfoldPS L2220Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2220Bank {x : Fin 6 → ℝ} (hx : x ∈ L2220Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2220TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2221 -/

def L2221Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2221Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2221Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2221Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2221Cert : NLICert6 := mkRad2Cert L2221Lo L2221Hi L2221Cq L2221Wq

def L2221W : Fin 6 → PInt := rad2W L2221Cert

theorem L2221W_le : ∀ i, (L2221Cert.wq i).toQ ≤ (L2221W i).toQ := rad2W_le _

theorem L2221W_nonneg : ∀ i, 0 ≤ (L2221Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2221Wq i).toQ := by fin_cases i <;> norm_num [L2221Wq, QR.toQ]
  exact h

theorem L2221Shape : L2221Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2221Hlo : ∀ i, ((L2221Lo i).toQ : ℝ) ≤ ((L2221Cq i).toQ : ℝ) := by
  intro i
  have h : (L2221Lo i).toQ ≤ (L2221Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2221Hhi : ∀ i, ((L2221Cq i).toQ : ℝ) ≤ ((L2221Hi i).toQ : ℝ) := by
  intro i
  have h : (L2221Cq i).toQ ≤ (L2221Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2221Hwlo : ∀ i, ((L2221Cq i).toQ : ℝ) - ((L2221Lo i).toQ : ℝ) ≤ ((L2221Wq i).toQ : ℝ) := by
  intro i
  have h : (L2221Cq i).toQ - (L2221Lo i).toQ ≤ (L2221Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2221Hwhi : ∀ i, ((L2221Hi i).toQ : ℝ) - ((L2221Cq i).toQ : ℝ) ≤ ((L2221Wq i).toQ : ℝ) := by
  intro i
  have h : (L2221Hi i).toQ - (L2221Cq i).toQ ≤ (L2221Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2221Ctx : NLCtx L2221Cert :=
  mkCtx L2221Cert L2221Hlo L2221Hhi L2221Hwlo L2221Hwhi

/-- **The packed terminal accepts `L2221`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2221Term : pCheckTerm L2221W L2221Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2221TermPos : ∀ x ∈ L2221Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2221Ctx) L2221W_le L2221W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2221Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2221Shape pshapes_len)
    L2221Shape hpos hfoldPS L2221Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2221Bank {x : Fin 6 → ℝ} (hx : x ∈ L2221Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2221TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2222 -/

def L2222Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2222Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2222Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2222Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2222Cert : NLICert6 := mkRad2Cert L2222Lo L2222Hi L2222Cq L2222Wq

def L2222W : Fin 6 → PInt := rad2W L2222Cert

theorem L2222W_le : ∀ i, (L2222Cert.wq i).toQ ≤ (L2222W i).toQ := rad2W_le _

theorem L2222W_nonneg : ∀ i, 0 ≤ (L2222Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2222Wq i).toQ := by fin_cases i <;> norm_num [L2222Wq, QR.toQ]
  exact h

theorem L2222Shape : L2222Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2222Hlo : ∀ i, ((L2222Lo i).toQ : ℝ) ≤ ((L2222Cq i).toQ : ℝ) := by
  intro i
  have h : (L2222Lo i).toQ ≤ (L2222Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2222Hhi : ∀ i, ((L2222Cq i).toQ : ℝ) ≤ ((L2222Hi i).toQ : ℝ) := by
  intro i
  have h : (L2222Cq i).toQ ≤ (L2222Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2222Hwlo : ∀ i, ((L2222Cq i).toQ : ℝ) - ((L2222Lo i).toQ : ℝ) ≤ ((L2222Wq i).toQ : ℝ) := by
  intro i
  have h : (L2222Cq i).toQ - (L2222Lo i).toQ ≤ (L2222Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2222Hwhi : ∀ i, ((L2222Hi i).toQ : ℝ) - ((L2222Cq i).toQ : ℝ) ≤ ((L2222Wq i).toQ : ℝ) := by
  intro i
  have h : (L2222Hi i).toQ - (L2222Cq i).toQ ≤ (L2222Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2222Ctx : NLCtx L2222Cert :=
  mkCtx L2222Cert L2222Hlo L2222Hhi L2222Hwlo L2222Hwhi

/-- **The packed terminal accepts `L2222`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2222Term : pCheckTerm L2222W L2222Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2222TermPos : ∀ x ∈ L2222Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2222Ctx) L2222W_le L2222W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2222Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2222Shape pshapes_len)
    L2222Shape hpos hfoldPS L2222Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2222Bank {x : Fin 6 → ℝ} (hx : x ∈ L2222Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2222TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2223 -/

def L2223Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2223Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L2223Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2223Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2223Cert : NLICert6 := mkRad2Cert L2223Lo L2223Hi L2223Cq L2223Wq

def L2223W : Fin 6 → PInt := rad2W L2223Cert

theorem L2223W_le : ∀ i, (L2223Cert.wq i).toQ ≤ (L2223W i).toQ := rad2W_le _

theorem L2223W_nonneg : ∀ i, 0 ≤ (L2223Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2223Wq i).toQ := by fin_cases i <;> norm_num [L2223Wq, QR.toQ]
  exact h

theorem L2223Shape : L2223Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2223Hlo : ∀ i, ((L2223Lo i).toQ : ℝ) ≤ ((L2223Cq i).toQ : ℝ) := by
  intro i
  have h : (L2223Lo i).toQ ≤ (L2223Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2223Hhi : ∀ i, ((L2223Cq i).toQ : ℝ) ≤ ((L2223Hi i).toQ : ℝ) := by
  intro i
  have h : (L2223Cq i).toQ ≤ (L2223Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2223Hwlo : ∀ i, ((L2223Cq i).toQ : ℝ) - ((L2223Lo i).toQ : ℝ) ≤ ((L2223Wq i).toQ : ℝ) := by
  intro i
  have h : (L2223Cq i).toQ - (L2223Lo i).toQ ≤ (L2223Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2223Hwhi : ∀ i, ((L2223Hi i).toQ : ℝ) - ((L2223Cq i).toQ : ℝ) ≤ ((L2223Wq i).toQ : ℝ) := by
  intro i
  have h : (L2223Hi i).toQ - (L2223Cq i).toQ ≤ (L2223Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2223Ctx : NLCtx L2223Cert :=
  mkCtx L2223Cert L2223Hlo L2223Hhi L2223Hwlo L2223Hwhi

/-- **The packed terminal accepts `L2223`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2223Term : pCheckTerm L2223W L2223Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2223TermPos : ∀ x ∈ L2223Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2223Ctx) L2223W_le L2223W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2223Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2223Shape pshapes_len)
    L2223Shape hpos hfoldPS L2223Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2223Bank {x : Fin 6 → ℝ} (hx : x ∈ L2223Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2223TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
