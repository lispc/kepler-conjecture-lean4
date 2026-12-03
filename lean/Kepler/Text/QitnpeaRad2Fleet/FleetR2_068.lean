/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_068 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1088 -/

def L1088Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1088Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1088Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1088Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1088Cert : NLICert6 := mkRad2Cert L1088Lo L1088Hi L1088Cq L1088Wq

def L1088W : Fin 6 → PInt := rad2W L1088Cert

theorem L1088W_le : ∀ i, (L1088Cert.wq i).toQ ≤ (L1088W i).toQ := rad2W_le _

theorem L1088W_nonneg : ∀ i, 0 ≤ (L1088Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1088Wq i).toQ := by fin_cases i <;> norm_num [L1088Wq, QR.toQ]
  exact h

theorem L1088Shape : L1088Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1088Hlo : ∀ i, ((L1088Lo i).toQ : ℝ) ≤ ((L1088Cq i).toQ : ℝ) := by
  intro i
  have h : (L1088Lo i).toQ ≤ (L1088Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1088Hhi : ∀ i, ((L1088Cq i).toQ : ℝ) ≤ ((L1088Hi i).toQ : ℝ) := by
  intro i
  have h : (L1088Cq i).toQ ≤ (L1088Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1088Hwlo : ∀ i, ((L1088Cq i).toQ : ℝ) - ((L1088Lo i).toQ : ℝ) ≤ ((L1088Wq i).toQ : ℝ) := by
  intro i
  have h : (L1088Cq i).toQ - (L1088Lo i).toQ ≤ (L1088Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1088Hwhi : ∀ i, ((L1088Hi i).toQ : ℝ) - ((L1088Cq i).toQ : ℝ) ≤ ((L1088Wq i).toQ : ℝ) := by
  intro i
  have h : (L1088Hi i).toQ - (L1088Cq i).toQ ≤ (L1088Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1088Ctx : NLCtx L1088Cert :=
  mkCtx L1088Cert L1088Hlo L1088Hhi L1088Hwlo L1088Hwhi

/-- **The packed terminal accepts `L1088`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1088Term : pCheckTerm L1088W L1088Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1088TermPos : ∀ x ∈ L1088Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1088Ctx) L1088W_le L1088W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1088Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1088Shape pshapes_len)
    L1088Shape hpos hfoldPS L1088Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1088Bank {x : Fin 6 → ℝ} (hx : x ∈ L1088Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1088TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1089 -/

def L1089Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1089Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1089Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1089Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1089Cert : NLICert6 := mkRad2Cert L1089Lo L1089Hi L1089Cq L1089Wq

def L1089W : Fin 6 → PInt := rad2W L1089Cert

theorem L1089W_le : ∀ i, (L1089Cert.wq i).toQ ≤ (L1089W i).toQ := rad2W_le _

theorem L1089W_nonneg : ∀ i, 0 ≤ (L1089Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1089Wq i).toQ := by fin_cases i <;> norm_num [L1089Wq, QR.toQ]
  exact h

theorem L1089Shape : L1089Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1089Hlo : ∀ i, ((L1089Lo i).toQ : ℝ) ≤ ((L1089Cq i).toQ : ℝ) := by
  intro i
  have h : (L1089Lo i).toQ ≤ (L1089Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1089Hhi : ∀ i, ((L1089Cq i).toQ : ℝ) ≤ ((L1089Hi i).toQ : ℝ) := by
  intro i
  have h : (L1089Cq i).toQ ≤ (L1089Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1089Hwlo : ∀ i, ((L1089Cq i).toQ : ℝ) - ((L1089Lo i).toQ : ℝ) ≤ ((L1089Wq i).toQ : ℝ) := by
  intro i
  have h : (L1089Cq i).toQ - (L1089Lo i).toQ ≤ (L1089Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1089Hwhi : ∀ i, ((L1089Hi i).toQ : ℝ) - ((L1089Cq i).toQ : ℝ) ≤ ((L1089Wq i).toQ : ℝ) := by
  intro i
  have h : (L1089Hi i).toQ - (L1089Cq i).toQ ≤ (L1089Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1089Ctx : NLCtx L1089Cert :=
  mkCtx L1089Cert L1089Hlo L1089Hhi L1089Hwlo L1089Hwhi

/-- **The packed terminal accepts `L1089`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1089Term : pCheckTerm L1089W L1089Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1089TermPos : ∀ x ∈ L1089Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1089Ctx) L1089W_le L1089W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1089Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1089Shape pshapes_len)
    L1089Shape hpos hfoldPS L1089Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1089Bank {x : Fin 6 → ℝ} (hx : x ∈ L1089Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1089TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1090 -/

def L1090Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1090Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1090Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1090Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1090Cert : NLICert6 := mkRad2Cert L1090Lo L1090Hi L1090Cq L1090Wq

def L1090W : Fin 6 → PInt := rad2W L1090Cert

theorem L1090W_le : ∀ i, (L1090Cert.wq i).toQ ≤ (L1090W i).toQ := rad2W_le _

theorem L1090W_nonneg : ∀ i, 0 ≤ (L1090Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1090Wq i).toQ := by fin_cases i <;> norm_num [L1090Wq, QR.toQ]
  exact h

theorem L1090Shape : L1090Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1090Hlo : ∀ i, ((L1090Lo i).toQ : ℝ) ≤ ((L1090Cq i).toQ : ℝ) := by
  intro i
  have h : (L1090Lo i).toQ ≤ (L1090Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1090Hhi : ∀ i, ((L1090Cq i).toQ : ℝ) ≤ ((L1090Hi i).toQ : ℝ) := by
  intro i
  have h : (L1090Cq i).toQ ≤ (L1090Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1090Hwlo : ∀ i, ((L1090Cq i).toQ : ℝ) - ((L1090Lo i).toQ : ℝ) ≤ ((L1090Wq i).toQ : ℝ) := by
  intro i
  have h : (L1090Cq i).toQ - (L1090Lo i).toQ ≤ (L1090Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1090Hwhi : ∀ i, ((L1090Hi i).toQ : ℝ) - ((L1090Cq i).toQ : ℝ) ≤ ((L1090Wq i).toQ : ℝ) := by
  intro i
  have h : (L1090Hi i).toQ - (L1090Cq i).toQ ≤ (L1090Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1090Ctx : NLCtx L1090Cert :=
  mkCtx L1090Cert L1090Hlo L1090Hhi L1090Hwlo L1090Hwhi

/-- **The packed terminal accepts `L1090`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1090Term : pCheckTerm L1090W L1090Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1090TermPos : ∀ x ∈ L1090Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1090Ctx) L1090W_le L1090W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1090Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1090Shape pshapes_len)
    L1090Shape hpos hfoldPS L1090Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1090Bank {x : Fin 6 → ℝ} (hx : x ∈ L1090Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1090TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1091 -/

def L1091Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1091Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1091Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1091Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1091Cert : NLICert6 := mkRad2Cert L1091Lo L1091Hi L1091Cq L1091Wq

def L1091W : Fin 6 → PInt := rad2W L1091Cert

theorem L1091W_le : ∀ i, (L1091Cert.wq i).toQ ≤ (L1091W i).toQ := rad2W_le _

theorem L1091W_nonneg : ∀ i, 0 ≤ (L1091Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1091Wq i).toQ := by fin_cases i <;> norm_num [L1091Wq, QR.toQ]
  exact h

theorem L1091Shape : L1091Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1091Hlo : ∀ i, ((L1091Lo i).toQ : ℝ) ≤ ((L1091Cq i).toQ : ℝ) := by
  intro i
  have h : (L1091Lo i).toQ ≤ (L1091Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1091Hhi : ∀ i, ((L1091Cq i).toQ : ℝ) ≤ ((L1091Hi i).toQ : ℝ) := by
  intro i
  have h : (L1091Cq i).toQ ≤ (L1091Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1091Hwlo : ∀ i, ((L1091Cq i).toQ : ℝ) - ((L1091Lo i).toQ : ℝ) ≤ ((L1091Wq i).toQ : ℝ) := by
  intro i
  have h : (L1091Cq i).toQ - (L1091Lo i).toQ ≤ (L1091Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1091Hwhi : ∀ i, ((L1091Hi i).toQ : ℝ) - ((L1091Cq i).toQ : ℝ) ≤ ((L1091Wq i).toQ : ℝ) := by
  intro i
  have h : (L1091Hi i).toQ - (L1091Cq i).toQ ≤ (L1091Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1091Ctx : NLCtx L1091Cert :=
  mkCtx L1091Cert L1091Hlo L1091Hhi L1091Hwlo L1091Hwhi

/-- **The packed terminal accepts `L1091`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1091Term : pCheckTerm L1091W L1091Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1091TermPos : ∀ x ∈ L1091Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1091Ctx) L1091W_le L1091W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1091Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1091Shape pshapes_len)
    L1091Shape hpos hfoldPS L1091Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1091Bank {x : Fin 6 → ℝ} (hx : x ∈ L1091Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1091TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1092 -/

def L1092Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1092Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1092Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1092Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1092Cert : NLICert6 := mkRad2Cert L1092Lo L1092Hi L1092Cq L1092Wq

def L1092W : Fin 6 → PInt := rad2W L1092Cert

theorem L1092W_le : ∀ i, (L1092Cert.wq i).toQ ≤ (L1092W i).toQ := rad2W_le _

theorem L1092W_nonneg : ∀ i, 0 ≤ (L1092Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1092Wq i).toQ := by fin_cases i <;> norm_num [L1092Wq, QR.toQ]
  exact h

theorem L1092Shape : L1092Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1092Hlo : ∀ i, ((L1092Lo i).toQ : ℝ) ≤ ((L1092Cq i).toQ : ℝ) := by
  intro i
  have h : (L1092Lo i).toQ ≤ (L1092Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1092Hhi : ∀ i, ((L1092Cq i).toQ : ℝ) ≤ ((L1092Hi i).toQ : ℝ) := by
  intro i
  have h : (L1092Cq i).toQ ≤ (L1092Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1092Hwlo : ∀ i, ((L1092Cq i).toQ : ℝ) - ((L1092Lo i).toQ : ℝ) ≤ ((L1092Wq i).toQ : ℝ) := by
  intro i
  have h : (L1092Cq i).toQ - (L1092Lo i).toQ ≤ (L1092Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1092Hwhi : ∀ i, ((L1092Hi i).toQ : ℝ) - ((L1092Cq i).toQ : ℝ) ≤ ((L1092Wq i).toQ : ℝ) := by
  intro i
  have h : (L1092Hi i).toQ - (L1092Cq i).toQ ≤ (L1092Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1092Ctx : NLCtx L1092Cert :=
  mkCtx L1092Cert L1092Hlo L1092Hhi L1092Hwlo L1092Hwhi

/-- **The packed terminal accepts `L1092`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1092Term : pCheckTerm L1092W L1092Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1092TermPos : ∀ x ∈ L1092Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1092Ctx) L1092W_le L1092W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1092Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1092Shape pshapes_len)
    L1092Shape hpos hfoldPS L1092Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1092Bank {x : Fin 6 → ℝ} (hx : x ∈ L1092Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1092TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1093 -/

def L1093Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1093Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1093Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1093Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1093Cert : NLICert6 := mkRad2Cert L1093Lo L1093Hi L1093Cq L1093Wq

def L1093W : Fin 6 → PInt := rad2W L1093Cert

theorem L1093W_le : ∀ i, (L1093Cert.wq i).toQ ≤ (L1093W i).toQ := rad2W_le _

theorem L1093W_nonneg : ∀ i, 0 ≤ (L1093Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1093Wq i).toQ := by fin_cases i <;> norm_num [L1093Wq, QR.toQ]
  exact h

theorem L1093Shape : L1093Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1093Hlo : ∀ i, ((L1093Lo i).toQ : ℝ) ≤ ((L1093Cq i).toQ : ℝ) := by
  intro i
  have h : (L1093Lo i).toQ ≤ (L1093Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1093Hhi : ∀ i, ((L1093Cq i).toQ : ℝ) ≤ ((L1093Hi i).toQ : ℝ) := by
  intro i
  have h : (L1093Cq i).toQ ≤ (L1093Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1093Hwlo : ∀ i, ((L1093Cq i).toQ : ℝ) - ((L1093Lo i).toQ : ℝ) ≤ ((L1093Wq i).toQ : ℝ) := by
  intro i
  have h : (L1093Cq i).toQ - (L1093Lo i).toQ ≤ (L1093Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1093Hwhi : ∀ i, ((L1093Hi i).toQ : ℝ) - ((L1093Cq i).toQ : ℝ) ≤ ((L1093Wq i).toQ : ℝ) := by
  intro i
  have h : (L1093Hi i).toQ - (L1093Cq i).toQ ≤ (L1093Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1093Ctx : NLCtx L1093Cert :=
  mkCtx L1093Cert L1093Hlo L1093Hhi L1093Hwlo L1093Hwhi

/-- **The packed terminal accepts `L1093`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1093Term : pCheckTerm L1093W L1093Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1093TermPos : ∀ x ∈ L1093Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1093Ctx) L1093W_le L1093W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1093Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1093Shape pshapes_len)
    L1093Shape hpos hfoldPS L1093Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1093Bank {x : Fin 6 → ℝ} (hx : x ∈ L1093Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1093TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1094 -/

def L1094Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1094Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1094Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1094Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1094Cert : NLICert6 := mkRad2Cert L1094Lo L1094Hi L1094Cq L1094Wq

def L1094W : Fin 6 → PInt := rad2W L1094Cert

theorem L1094W_le : ∀ i, (L1094Cert.wq i).toQ ≤ (L1094W i).toQ := rad2W_le _

theorem L1094W_nonneg : ∀ i, 0 ≤ (L1094Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1094Wq i).toQ := by fin_cases i <;> norm_num [L1094Wq, QR.toQ]
  exact h

theorem L1094Shape : L1094Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1094Hlo : ∀ i, ((L1094Lo i).toQ : ℝ) ≤ ((L1094Cq i).toQ : ℝ) := by
  intro i
  have h : (L1094Lo i).toQ ≤ (L1094Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1094Hhi : ∀ i, ((L1094Cq i).toQ : ℝ) ≤ ((L1094Hi i).toQ : ℝ) := by
  intro i
  have h : (L1094Cq i).toQ ≤ (L1094Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1094Hwlo : ∀ i, ((L1094Cq i).toQ : ℝ) - ((L1094Lo i).toQ : ℝ) ≤ ((L1094Wq i).toQ : ℝ) := by
  intro i
  have h : (L1094Cq i).toQ - (L1094Lo i).toQ ≤ (L1094Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1094Hwhi : ∀ i, ((L1094Hi i).toQ : ℝ) - ((L1094Cq i).toQ : ℝ) ≤ ((L1094Wq i).toQ : ℝ) := by
  intro i
  have h : (L1094Hi i).toQ - (L1094Cq i).toQ ≤ (L1094Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1094Ctx : NLCtx L1094Cert :=
  mkCtx L1094Cert L1094Hlo L1094Hhi L1094Hwlo L1094Hwhi

/-- **The packed terminal accepts `L1094`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1094Term : pCheckTerm L1094W L1094Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1094TermPos : ∀ x ∈ L1094Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1094Ctx) L1094W_le L1094W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1094Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1094Shape pshapes_len)
    L1094Shape hpos hfoldPS L1094Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1094Bank {x : Fin 6 → ℝ} (hx : x ∈ L1094Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1094TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1095 -/

def L1095Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1095Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1095Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1095Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1095Cert : NLICert6 := mkRad2Cert L1095Lo L1095Hi L1095Cq L1095Wq

def L1095W : Fin 6 → PInt := rad2W L1095Cert

theorem L1095W_le : ∀ i, (L1095Cert.wq i).toQ ≤ (L1095W i).toQ := rad2W_le _

theorem L1095W_nonneg : ∀ i, 0 ≤ (L1095Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1095Wq i).toQ := by fin_cases i <;> norm_num [L1095Wq, QR.toQ]
  exact h

theorem L1095Shape : L1095Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1095Hlo : ∀ i, ((L1095Lo i).toQ : ℝ) ≤ ((L1095Cq i).toQ : ℝ) := by
  intro i
  have h : (L1095Lo i).toQ ≤ (L1095Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1095Hhi : ∀ i, ((L1095Cq i).toQ : ℝ) ≤ ((L1095Hi i).toQ : ℝ) := by
  intro i
  have h : (L1095Cq i).toQ ≤ (L1095Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1095Hwlo : ∀ i, ((L1095Cq i).toQ : ℝ) - ((L1095Lo i).toQ : ℝ) ≤ ((L1095Wq i).toQ : ℝ) := by
  intro i
  have h : (L1095Cq i).toQ - (L1095Lo i).toQ ≤ (L1095Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1095Hwhi : ∀ i, ((L1095Hi i).toQ : ℝ) - ((L1095Cq i).toQ : ℝ) ≤ ((L1095Wq i).toQ : ℝ) := by
  intro i
  have h : (L1095Hi i).toQ - (L1095Cq i).toQ ≤ (L1095Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1095Ctx : NLCtx L1095Cert :=
  mkCtx L1095Cert L1095Hlo L1095Hhi L1095Hwlo L1095Hwhi

/-- **The packed terminal accepts `L1095`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1095Term : pCheckTerm L1095W L1095Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1095TermPos : ∀ x ∈ L1095Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1095Ctx) L1095W_le L1095W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1095Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1095Shape pshapes_len)
    L1095Shape hpos hfoldPS L1095Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1095Bank {x : Fin 6 → ℝ} (hx : x ∈ L1095Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1095TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1096 -/

def L1096Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1096Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1096Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1096Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1096Cert : NLICert6 := mkRad2Cert L1096Lo L1096Hi L1096Cq L1096Wq

def L1096W : Fin 6 → PInt := rad2W L1096Cert

theorem L1096W_le : ∀ i, (L1096Cert.wq i).toQ ≤ (L1096W i).toQ := rad2W_le _

theorem L1096W_nonneg : ∀ i, 0 ≤ (L1096Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1096Wq i).toQ := by fin_cases i <;> norm_num [L1096Wq, QR.toQ]
  exact h

theorem L1096Shape : L1096Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1096Hlo : ∀ i, ((L1096Lo i).toQ : ℝ) ≤ ((L1096Cq i).toQ : ℝ) := by
  intro i
  have h : (L1096Lo i).toQ ≤ (L1096Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1096Hhi : ∀ i, ((L1096Cq i).toQ : ℝ) ≤ ((L1096Hi i).toQ : ℝ) := by
  intro i
  have h : (L1096Cq i).toQ ≤ (L1096Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1096Hwlo : ∀ i, ((L1096Cq i).toQ : ℝ) - ((L1096Lo i).toQ : ℝ) ≤ ((L1096Wq i).toQ : ℝ) := by
  intro i
  have h : (L1096Cq i).toQ - (L1096Lo i).toQ ≤ (L1096Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1096Hwhi : ∀ i, ((L1096Hi i).toQ : ℝ) - ((L1096Cq i).toQ : ℝ) ≤ ((L1096Wq i).toQ : ℝ) := by
  intro i
  have h : (L1096Hi i).toQ - (L1096Cq i).toQ ≤ (L1096Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1096Ctx : NLCtx L1096Cert :=
  mkCtx L1096Cert L1096Hlo L1096Hhi L1096Hwlo L1096Hwhi

/-- **The packed terminal accepts `L1096`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1096Term : pCheckTerm L1096W L1096Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1096TermPos : ∀ x ∈ L1096Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1096Ctx) L1096W_le L1096W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1096Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1096Shape pshapes_len)
    L1096Shape hpos hfoldPS L1096Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1096Bank {x : Fin 6 → ℝ} (hx : x ∈ L1096Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1096TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1097 -/

def L1097Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1097Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1097Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1097Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1097Cert : NLICert6 := mkRad2Cert L1097Lo L1097Hi L1097Cq L1097Wq

def L1097W : Fin 6 → PInt := rad2W L1097Cert

theorem L1097W_le : ∀ i, (L1097Cert.wq i).toQ ≤ (L1097W i).toQ := rad2W_le _

theorem L1097W_nonneg : ∀ i, 0 ≤ (L1097Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1097Wq i).toQ := by fin_cases i <;> norm_num [L1097Wq, QR.toQ]
  exact h

theorem L1097Shape : L1097Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1097Hlo : ∀ i, ((L1097Lo i).toQ : ℝ) ≤ ((L1097Cq i).toQ : ℝ) := by
  intro i
  have h : (L1097Lo i).toQ ≤ (L1097Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1097Hhi : ∀ i, ((L1097Cq i).toQ : ℝ) ≤ ((L1097Hi i).toQ : ℝ) := by
  intro i
  have h : (L1097Cq i).toQ ≤ (L1097Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1097Hwlo : ∀ i, ((L1097Cq i).toQ : ℝ) - ((L1097Lo i).toQ : ℝ) ≤ ((L1097Wq i).toQ : ℝ) := by
  intro i
  have h : (L1097Cq i).toQ - (L1097Lo i).toQ ≤ (L1097Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1097Hwhi : ∀ i, ((L1097Hi i).toQ : ℝ) - ((L1097Cq i).toQ : ℝ) ≤ ((L1097Wq i).toQ : ℝ) := by
  intro i
  have h : (L1097Hi i).toQ - (L1097Cq i).toQ ≤ (L1097Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1097Ctx : NLCtx L1097Cert :=
  mkCtx L1097Cert L1097Hlo L1097Hhi L1097Hwlo L1097Hwhi

/-- **The packed terminal accepts `L1097`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1097Term : pCheckTerm L1097W L1097Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1097TermPos : ∀ x ∈ L1097Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1097Ctx) L1097W_le L1097W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1097Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1097Shape pshapes_len)
    L1097Shape hpos hfoldPS L1097Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1097Bank {x : Fin 6 → ℝ} (hx : x ∈ L1097Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1097TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1098 -/

def L1098Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1098Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1098Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1098Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1098Cert : NLICert6 := mkRad2Cert L1098Lo L1098Hi L1098Cq L1098Wq

def L1098W : Fin 6 → PInt := rad2W L1098Cert

theorem L1098W_le : ∀ i, (L1098Cert.wq i).toQ ≤ (L1098W i).toQ := rad2W_le _

theorem L1098W_nonneg : ∀ i, 0 ≤ (L1098Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1098Wq i).toQ := by fin_cases i <;> norm_num [L1098Wq, QR.toQ]
  exact h

theorem L1098Shape : L1098Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1098Hlo : ∀ i, ((L1098Lo i).toQ : ℝ) ≤ ((L1098Cq i).toQ : ℝ) := by
  intro i
  have h : (L1098Lo i).toQ ≤ (L1098Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1098Hhi : ∀ i, ((L1098Cq i).toQ : ℝ) ≤ ((L1098Hi i).toQ : ℝ) := by
  intro i
  have h : (L1098Cq i).toQ ≤ (L1098Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1098Hwlo : ∀ i, ((L1098Cq i).toQ : ℝ) - ((L1098Lo i).toQ : ℝ) ≤ ((L1098Wq i).toQ : ℝ) := by
  intro i
  have h : (L1098Cq i).toQ - (L1098Lo i).toQ ≤ (L1098Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1098Hwhi : ∀ i, ((L1098Hi i).toQ : ℝ) - ((L1098Cq i).toQ : ℝ) ≤ ((L1098Wq i).toQ : ℝ) := by
  intro i
  have h : (L1098Hi i).toQ - (L1098Cq i).toQ ≤ (L1098Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1098Ctx : NLCtx L1098Cert :=
  mkCtx L1098Cert L1098Hlo L1098Hhi L1098Hwlo L1098Hwhi

/-- **The packed terminal accepts `L1098`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1098Term : pCheckTerm L1098W L1098Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1098TermPos : ∀ x ∈ L1098Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1098Ctx) L1098W_le L1098W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1098Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1098Shape pshapes_len)
    L1098Shape hpos hfoldPS L1098Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1098Bank {x : Fin 6 → ℝ} (hx : x ∈ L1098Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1098TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1099 -/

def L1099Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1099Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1099Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1099Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1099Cert : NLICert6 := mkRad2Cert L1099Lo L1099Hi L1099Cq L1099Wq

def L1099W : Fin 6 → PInt := rad2W L1099Cert

theorem L1099W_le : ∀ i, (L1099Cert.wq i).toQ ≤ (L1099W i).toQ := rad2W_le _

theorem L1099W_nonneg : ∀ i, 0 ≤ (L1099Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1099Wq i).toQ := by fin_cases i <;> norm_num [L1099Wq, QR.toQ]
  exact h

theorem L1099Shape : L1099Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1099Hlo : ∀ i, ((L1099Lo i).toQ : ℝ) ≤ ((L1099Cq i).toQ : ℝ) := by
  intro i
  have h : (L1099Lo i).toQ ≤ (L1099Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1099Hhi : ∀ i, ((L1099Cq i).toQ : ℝ) ≤ ((L1099Hi i).toQ : ℝ) := by
  intro i
  have h : (L1099Cq i).toQ ≤ (L1099Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1099Hwlo : ∀ i, ((L1099Cq i).toQ : ℝ) - ((L1099Lo i).toQ : ℝ) ≤ ((L1099Wq i).toQ : ℝ) := by
  intro i
  have h : (L1099Cq i).toQ - (L1099Lo i).toQ ≤ (L1099Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1099Hwhi : ∀ i, ((L1099Hi i).toQ : ℝ) - ((L1099Cq i).toQ : ℝ) ≤ ((L1099Wq i).toQ : ℝ) := by
  intro i
  have h : (L1099Hi i).toQ - (L1099Cq i).toQ ≤ (L1099Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1099Ctx : NLCtx L1099Cert :=
  mkCtx L1099Cert L1099Hlo L1099Hhi L1099Hwlo L1099Hwhi

/-- **The packed terminal accepts `L1099`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1099Term : pCheckTerm L1099W L1099Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1099TermPos : ∀ x ∈ L1099Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1099Ctx) L1099W_le L1099W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1099Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1099Shape pshapes_len)
    L1099Shape hpos hfoldPS L1099Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1099Bank {x : Fin 6 → ℝ} (hx : x ∈ L1099Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1099TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1100 -/

def L1100Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1100Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1100Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1100Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1100Cert : NLICert6 := mkRad2Cert L1100Lo L1100Hi L1100Cq L1100Wq

def L1100W : Fin 6 → PInt := rad2W L1100Cert

theorem L1100W_le : ∀ i, (L1100Cert.wq i).toQ ≤ (L1100W i).toQ := rad2W_le _

theorem L1100W_nonneg : ∀ i, 0 ≤ (L1100Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1100Wq i).toQ := by fin_cases i <;> norm_num [L1100Wq, QR.toQ]
  exact h

theorem L1100Shape : L1100Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1100Hlo : ∀ i, ((L1100Lo i).toQ : ℝ) ≤ ((L1100Cq i).toQ : ℝ) := by
  intro i
  have h : (L1100Lo i).toQ ≤ (L1100Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1100Hhi : ∀ i, ((L1100Cq i).toQ : ℝ) ≤ ((L1100Hi i).toQ : ℝ) := by
  intro i
  have h : (L1100Cq i).toQ ≤ (L1100Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1100Hwlo : ∀ i, ((L1100Cq i).toQ : ℝ) - ((L1100Lo i).toQ : ℝ) ≤ ((L1100Wq i).toQ : ℝ) := by
  intro i
  have h : (L1100Cq i).toQ - (L1100Lo i).toQ ≤ (L1100Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1100Hwhi : ∀ i, ((L1100Hi i).toQ : ℝ) - ((L1100Cq i).toQ : ℝ) ≤ ((L1100Wq i).toQ : ℝ) := by
  intro i
  have h : (L1100Hi i).toQ - (L1100Cq i).toQ ≤ (L1100Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1100Ctx : NLCtx L1100Cert :=
  mkCtx L1100Cert L1100Hlo L1100Hhi L1100Hwlo L1100Hwhi

/-- **The packed terminal accepts `L1100`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1100Term : pCheckTerm L1100W L1100Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1100TermPos : ∀ x ∈ L1100Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1100Ctx) L1100W_le L1100W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1100Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1100Shape pshapes_len)
    L1100Shape hpos hfoldPS L1100Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1100Bank {x : Fin 6 → ℝ} (hx : x ∈ L1100Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1100TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1101 -/

def L1101Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1101Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1101Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1101Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1101Cert : NLICert6 := mkRad2Cert L1101Lo L1101Hi L1101Cq L1101Wq

def L1101W : Fin 6 → PInt := rad2W L1101Cert

theorem L1101W_le : ∀ i, (L1101Cert.wq i).toQ ≤ (L1101W i).toQ := rad2W_le _

theorem L1101W_nonneg : ∀ i, 0 ≤ (L1101Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1101Wq i).toQ := by fin_cases i <;> norm_num [L1101Wq, QR.toQ]
  exact h

theorem L1101Shape : L1101Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1101Hlo : ∀ i, ((L1101Lo i).toQ : ℝ) ≤ ((L1101Cq i).toQ : ℝ) := by
  intro i
  have h : (L1101Lo i).toQ ≤ (L1101Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1101Hhi : ∀ i, ((L1101Cq i).toQ : ℝ) ≤ ((L1101Hi i).toQ : ℝ) := by
  intro i
  have h : (L1101Cq i).toQ ≤ (L1101Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1101Hwlo : ∀ i, ((L1101Cq i).toQ : ℝ) - ((L1101Lo i).toQ : ℝ) ≤ ((L1101Wq i).toQ : ℝ) := by
  intro i
  have h : (L1101Cq i).toQ - (L1101Lo i).toQ ≤ (L1101Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1101Hwhi : ∀ i, ((L1101Hi i).toQ : ℝ) - ((L1101Cq i).toQ : ℝ) ≤ ((L1101Wq i).toQ : ℝ) := by
  intro i
  have h : (L1101Hi i).toQ - (L1101Cq i).toQ ≤ (L1101Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1101Ctx : NLCtx L1101Cert :=
  mkCtx L1101Cert L1101Hlo L1101Hhi L1101Hwlo L1101Hwhi

/-- **The packed terminal accepts `L1101`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1101Term : pCheckTerm L1101W L1101Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1101TermPos : ∀ x ∈ L1101Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1101Ctx) L1101W_le L1101W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1101Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1101Shape pshapes_len)
    L1101Shape hpos hfoldPS L1101Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1101Bank {x : Fin 6 → ℝ} (hx : x ∈ L1101Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1101TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1102 -/

def L1102Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1102Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1102Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1102Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1102Cert : NLICert6 := mkRad2Cert L1102Lo L1102Hi L1102Cq L1102Wq

def L1102W : Fin 6 → PInt := rad2W L1102Cert

theorem L1102W_le : ∀ i, (L1102Cert.wq i).toQ ≤ (L1102W i).toQ := rad2W_le _

theorem L1102W_nonneg : ∀ i, 0 ≤ (L1102Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1102Wq i).toQ := by fin_cases i <;> norm_num [L1102Wq, QR.toQ]
  exact h

theorem L1102Shape : L1102Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1102Hlo : ∀ i, ((L1102Lo i).toQ : ℝ) ≤ ((L1102Cq i).toQ : ℝ) := by
  intro i
  have h : (L1102Lo i).toQ ≤ (L1102Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1102Hhi : ∀ i, ((L1102Cq i).toQ : ℝ) ≤ ((L1102Hi i).toQ : ℝ) := by
  intro i
  have h : (L1102Cq i).toQ ≤ (L1102Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1102Hwlo : ∀ i, ((L1102Cq i).toQ : ℝ) - ((L1102Lo i).toQ : ℝ) ≤ ((L1102Wq i).toQ : ℝ) := by
  intro i
  have h : (L1102Cq i).toQ - (L1102Lo i).toQ ≤ (L1102Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1102Hwhi : ∀ i, ((L1102Hi i).toQ : ℝ) - ((L1102Cq i).toQ : ℝ) ≤ ((L1102Wq i).toQ : ℝ) := by
  intro i
  have h : (L1102Hi i).toQ - (L1102Cq i).toQ ≤ (L1102Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1102Ctx : NLCtx L1102Cert :=
  mkCtx L1102Cert L1102Hlo L1102Hhi L1102Hwlo L1102Hwhi

/-- **The packed terminal accepts `L1102`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1102Term : pCheckTerm L1102W L1102Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1102TermPos : ∀ x ∈ L1102Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1102Ctx) L1102W_le L1102W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1102Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1102Shape pshapes_len)
    L1102Shape hpos hfoldPS L1102Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1102Bank {x : Fin 6 → ℝ} (hx : x ∈ L1102Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1102TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1103 -/

def L1103Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1103Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1103Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1103Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1103Cert : NLICert6 := mkRad2Cert L1103Lo L1103Hi L1103Cq L1103Wq

def L1103W : Fin 6 → PInt := rad2W L1103Cert

theorem L1103W_le : ∀ i, (L1103Cert.wq i).toQ ≤ (L1103W i).toQ := rad2W_le _

theorem L1103W_nonneg : ∀ i, 0 ≤ (L1103Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1103Wq i).toQ := by fin_cases i <;> norm_num [L1103Wq, QR.toQ]
  exact h

theorem L1103Shape : L1103Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1103Hlo : ∀ i, ((L1103Lo i).toQ : ℝ) ≤ ((L1103Cq i).toQ : ℝ) := by
  intro i
  have h : (L1103Lo i).toQ ≤ (L1103Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1103Hhi : ∀ i, ((L1103Cq i).toQ : ℝ) ≤ ((L1103Hi i).toQ : ℝ) := by
  intro i
  have h : (L1103Cq i).toQ ≤ (L1103Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1103Hwlo : ∀ i, ((L1103Cq i).toQ : ℝ) - ((L1103Lo i).toQ : ℝ) ≤ ((L1103Wq i).toQ : ℝ) := by
  intro i
  have h : (L1103Cq i).toQ - (L1103Lo i).toQ ≤ (L1103Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1103Hwhi : ∀ i, ((L1103Hi i).toQ : ℝ) - ((L1103Cq i).toQ : ℝ) ≤ ((L1103Wq i).toQ : ℝ) := by
  intro i
  have h : (L1103Hi i).toQ - (L1103Cq i).toQ ≤ (L1103Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1103Ctx : NLCtx L1103Cert :=
  mkCtx L1103Cert L1103Hlo L1103Hhi L1103Hwlo L1103Hwhi

/-- **The packed terminal accepts `L1103`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1103Term : pCheckTerm L1103W L1103Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1103TermPos : ∀ x ∈ L1103Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1103Ctx) L1103W_le L1103W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1103Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1103Shape pshapes_len)
    L1103Shape hpos hfoldPS L1103Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1103Bank {x : Fin 6 → ℝ} (hx : x ∈ L1103Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1103TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
