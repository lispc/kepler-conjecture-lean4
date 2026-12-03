/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_193 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3088 -/

def L3088Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3088Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3088Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3088Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3088Cert : NLICert6 := mkRad2Cert L3088Lo L3088Hi L3088Cq L3088Wq

def L3088W : Fin 6 → PInt := rad2W L3088Cert

theorem L3088W_le : ∀ i, (L3088Cert.wq i).toQ ≤ (L3088W i).toQ := rad2W_le _

theorem L3088W_nonneg : ∀ i, 0 ≤ (L3088Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3088Wq i).toQ := by fin_cases i <;> norm_num [L3088Wq, QR.toQ]
  exact h

theorem L3088Shape : L3088Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3088Hlo : ∀ i, ((L3088Lo i).toQ : ℝ) ≤ ((L3088Cq i).toQ : ℝ) := by
  intro i
  have h : (L3088Lo i).toQ ≤ (L3088Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3088Hhi : ∀ i, ((L3088Cq i).toQ : ℝ) ≤ ((L3088Hi i).toQ : ℝ) := by
  intro i
  have h : (L3088Cq i).toQ ≤ (L3088Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3088Hwlo : ∀ i, ((L3088Cq i).toQ : ℝ) - ((L3088Lo i).toQ : ℝ) ≤ ((L3088Wq i).toQ : ℝ) := by
  intro i
  have h : (L3088Cq i).toQ - (L3088Lo i).toQ ≤ (L3088Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3088Hwhi : ∀ i, ((L3088Hi i).toQ : ℝ) - ((L3088Cq i).toQ : ℝ) ≤ ((L3088Wq i).toQ : ℝ) := by
  intro i
  have h : (L3088Hi i).toQ - (L3088Cq i).toQ ≤ (L3088Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3088Ctx : NLCtx L3088Cert :=
  mkCtx L3088Cert L3088Hlo L3088Hhi L3088Hwlo L3088Hwhi

/-- **The packed terminal accepts `L3088`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3088Term : pCheckTerm L3088W L3088Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3088TermPos : ∀ x ∈ L3088Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3088Ctx) L3088W_le L3088W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3088Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3088Shape pshapes_len)
    L3088Shape hpos hfoldPS L3088Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3088Bank {x : Fin 6 → ℝ} (hx : x ∈ L3088Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3088TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3089 -/

def L3089Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3089Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3089Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3089Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3089Cert : NLICert6 := mkRad2Cert L3089Lo L3089Hi L3089Cq L3089Wq

def L3089W : Fin 6 → PInt := rad2W L3089Cert

theorem L3089W_le : ∀ i, (L3089Cert.wq i).toQ ≤ (L3089W i).toQ := rad2W_le _

theorem L3089W_nonneg : ∀ i, 0 ≤ (L3089Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3089Wq i).toQ := by fin_cases i <;> norm_num [L3089Wq, QR.toQ]
  exact h

theorem L3089Shape : L3089Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3089Hlo : ∀ i, ((L3089Lo i).toQ : ℝ) ≤ ((L3089Cq i).toQ : ℝ) := by
  intro i
  have h : (L3089Lo i).toQ ≤ (L3089Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3089Hhi : ∀ i, ((L3089Cq i).toQ : ℝ) ≤ ((L3089Hi i).toQ : ℝ) := by
  intro i
  have h : (L3089Cq i).toQ ≤ (L3089Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3089Hwlo : ∀ i, ((L3089Cq i).toQ : ℝ) - ((L3089Lo i).toQ : ℝ) ≤ ((L3089Wq i).toQ : ℝ) := by
  intro i
  have h : (L3089Cq i).toQ - (L3089Lo i).toQ ≤ (L3089Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3089Hwhi : ∀ i, ((L3089Hi i).toQ : ℝ) - ((L3089Cq i).toQ : ℝ) ≤ ((L3089Wq i).toQ : ℝ) := by
  intro i
  have h : (L3089Hi i).toQ - (L3089Cq i).toQ ≤ (L3089Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3089Ctx : NLCtx L3089Cert :=
  mkCtx L3089Cert L3089Hlo L3089Hhi L3089Hwlo L3089Hwhi

/-- **The packed terminal accepts `L3089`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3089Term : pCheckTerm L3089W L3089Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3089TermPos : ∀ x ∈ L3089Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3089Ctx) L3089W_le L3089W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3089Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3089Shape pshapes_len)
    L3089Shape hpos hfoldPS L3089Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3089Bank {x : Fin 6 → ℝ} (hx : x ∈ L3089Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3089TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3090 -/

def L3090Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3090Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3090Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3090Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3090Cert : NLICert6 := mkRad2Cert L3090Lo L3090Hi L3090Cq L3090Wq

def L3090W : Fin 6 → PInt := rad2W L3090Cert

theorem L3090W_le : ∀ i, (L3090Cert.wq i).toQ ≤ (L3090W i).toQ := rad2W_le _

theorem L3090W_nonneg : ∀ i, 0 ≤ (L3090Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3090Wq i).toQ := by fin_cases i <;> norm_num [L3090Wq, QR.toQ]
  exact h

theorem L3090Shape : L3090Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3090Hlo : ∀ i, ((L3090Lo i).toQ : ℝ) ≤ ((L3090Cq i).toQ : ℝ) := by
  intro i
  have h : (L3090Lo i).toQ ≤ (L3090Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3090Hhi : ∀ i, ((L3090Cq i).toQ : ℝ) ≤ ((L3090Hi i).toQ : ℝ) := by
  intro i
  have h : (L3090Cq i).toQ ≤ (L3090Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3090Hwlo : ∀ i, ((L3090Cq i).toQ : ℝ) - ((L3090Lo i).toQ : ℝ) ≤ ((L3090Wq i).toQ : ℝ) := by
  intro i
  have h : (L3090Cq i).toQ - (L3090Lo i).toQ ≤ (L3090Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3090Hwhi : ∀ i, ((L3090Hi i).toQ : ℝ) - ((L3090Cq i).toQ : ℝ) ≤ ((L3090Wq i).toQ : ℝ) := by
  intro i
  have h : (L3090Hi i).toQ - (L3090Cq i).toQ ≤ (L3090Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3090Ctx : NLCtx L3090Cert :=
  mkCtx L3090Cert L3090Hlo L3090Hhi L3090Hwlo L3090Hwhi

/-- **The packed terminal accepts `L3090`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3090Term : pCheckTerm L3090W L3090Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3090TermPos : ∀ x ∈ L3090Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3090Ctx) L3090W_le L3090W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3090Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3090Shape pshapes_len)
    L3090Shape hpos hfoldPS L3090Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3090Bank {x : Fin 6 → ℝ} (hx : x ∈ L3090Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3090TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3091 -/

def L3091Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3091Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3091Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3091Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3091Cert : NLICert6 := mkRad2Cert L3091Lo L3091Hi L3091Cq L3091Wq

def L3091W : Fin 6 → PInt := rad2W L3091Cert

theorem L3091W_le : ∀ i, (L3091Cert.wq i).toQ ≤ (L3091W i).toQ := rad2W_le _

theorem L3091W_nonneg : ∀ i, 0 ≤ (L3091Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3091Wq i).toQ := by fin_cases i <;> norm_num [L3091Wq, QR.toQ]
  exact h

theorem L3091Shape : L3091Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3091Hlo : ∀ i, ((L3091Lo i).toQ : ℝ) ≤ ((L3091Cq i).toQ : ℝ) := by
  intro i
  have h : (L3091Lo i).toQ ≤ (L3091Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3091Hhi : ∀ i, ((L3091Cq i).toQ : ℝ) ≤ ((L3091Hi i).toQ : ℝ) := by
  intro i
  have h : (L3091Cq i).toQ ≤ (L3091Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3091Hwlo : ∀ i, ((L3091Cq i).toQ : ℝ) - ((L3091Lo i).toQ : ℝ) ≤ ((L3091Wq i).toQ : ℝ) := by
  intro i
  have h : (L3091Cq i).toQ - (L3091Lo i).toQ ≤ (L3091Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3091Hwhi : ∀ i, ((L3091Hi i).toQ : ℝ) - ((L3091Cq i).toQ : ℝ) ≤ ((L3091Wq i).toQ : ℝ) := by
  intro i
  have h : (L3091Hi i).toQ - (L3091Cq i).toQ ≤ (L3091Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3091Ctx : NLCtx L3091Cert :=
  mkCtx L3091Cert L3091Hlo L3091Hhi L3091Hwlo L3091Hwhi

/-- **The packed terminal accepts `L3091`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3091Term : pCheckTerm L3091W L3091Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3091TermPos : ∀ x ∈ L3091Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3091Ctx) L3091W_le L3091W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3091Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3091Shape pshapes_len)
    L3091Shape hpos hfoldPS L3091Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3091Bank {x : Fin 6 → ℝ} (hx : x ∈ L3091Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3091TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3092 -/

def L3092Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3092Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3092Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3092Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3092Cert : NLICert6 := mkRad2Cert L3092Lo L3092Hi L3092Cq L3092Wq

def L3092W : Fin 6 → PInt := rad2W L3092Cert

theorem L3092W_le : ∀ i, (L3092Cert.wq i).toQ ≤ (L3092W i).toQ := rad2W_le _

theorem L3092W_nonneg : ∀ i, 0 ≤ (L3092Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3092Wq i).toQ := by fin_cases i <;> norm_num [L3092Wq, QR.toQ]
  exact h

theorem L3092Shape : L3092Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3092Hlo : ∀ i, ((L3092Lo i).toQ : ℝ) ≤ ((L3092Cq i).toQ : ℝ) := by
  intro i
  have h : (L3092Lo i).toQ ≤ (L3092Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3092Hhi : ∀ i, ((L3092Cq i).toQ : ℝ) ≤ ((L3092Hi i).toQ : ℝ) := by
  intro i
  have h : (L3092Cq i).toQ ≤ (L3092Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3092Hwlo : ∀ i, ((L3092Cq i).toQ : ℝ) - ((L3092Lo i).toQ : ℝ) ≤ ((L3092Wq i).toQ : ℝ) := by
  intro i
  have h : (L3092Cq i).toQ - (L3092Lo i).toQ ≤ (L3092Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3092Hwhi : ∀ i, ((L3092Hi i).toQ : ℝ) - ((L3092Cq i).toQ : ℝ) ≤ ((L3092Wq i).toQ : ℝ) := by
  intro i
  have h : (L3092Hi i).toQ - (L3092Cq i).toQ ≤ (L3092Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3092Ctx : NLCtx L3092Cert :=
  mkCtx L3092Cert L3092Hlo L3092Hhi L3092Hwlo L3092Hwhi

/-- **The packed terminal accepts `L3092`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3092Term : pCheckTerm L3092W L3092Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3092TermPos : ∀ x ∈ L3092Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3092Ctx) L3092W_le L3092W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3092Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3092Shape pshapes_len)
    L3092Shape hpos hfoldPS L3092Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3092Bank {x : Fin 6 → ℝ} (hx : x ∈ L3092Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3092TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3093 -/

def L3093Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3093Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3093Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3093Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3093Cert : NLICert6 := mkRad2Cert L3093Lo L3093Hi L3093Cq L3093Wq

def L3093W : Fin 6 → PInt := rad2W L3093Cert

theorem L3093W_le : ∀ i, (L3093Cert.wq i).toQ ≤ (L3093W i).toQ := rad2W_le _

theorem L3093W_nonneg : ∀ i, 0 ≤ (L3093Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3093Wq i).toQ := by fin_cases i <;> norm_num [L3093Wq, QR.toQ]
  exact h

theorem L3093Shape : L3093Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3093Hlo : ∀ i, ((L3093Lo i).toQ : ℝ) ≤ ((L3093Cq i).toQ : ℝ) := by
  intro i
  have h : (L3093Lo i).toQ ≤ (L3093Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3093Hhi : ∀ i, ((L3093Cq i).toQ : ℝ) ≤ ((L3093Hi i).toQ : ℝ) := by
  intro i
  have h : (L3093Cq i).toQ ≤ (L3093Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3093Hwlo : ∀ i, ((L3093Cq i).toQ : ℝ) - ((L3093Lo i).toQ : ℝ) ≤ ((L3093Wq i).toQ : ℝ) := by
  intro i
  have h : (L3093Cq i).toQ - (L3093Lo i).toQ ≤ (L3093Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3093Hwhi : ∀ i, ((L3093Hi i).toQ : ℝ) - ((L3093Cq i).toQ : ℝ) ≤ ((L3093Wq i).toQ : ℝ) := by
  intro i
  have h : (L3093Hi i).toQ - (L3093Cq i).toQ ≤ (L3093Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3093Ctx : NLCtx L3093Cert :=
  mkCtx L3093Cert L3093Hlo L3093Hhi L3093Hwlo L3093Hwhi

/-- **The packed terminal accepts `L3093`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3093Term : pCheckTerm L3093W L3093Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3093TermPos : ∀ x ∈ L3093Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3093Ctx) L3093W_le L3093W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3093Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3093Shape pshapes_len)
    L3093Shape hpos hfoldPS L3093Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3093Bank {x : Fin 6 → ℝ} (hx : x ∈ L3093Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3093TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3094 -/

def L3094Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3094Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3094Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3094Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3094Cert : NLICert6 := mkRad2Cert L3094Lo L3094Hi L3094Cq L3094Wq

def L3094W : Fin 6 → PInt := rad2W L3094Cert

theorem L3094W_le : ∀ i, (L3094Cert.wq i).toQ ≤ (L3094W i).toQ := rad2W_le _

theorem L3094W_nonneg : ∀ i, 0 ≤ (L3094Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3094Wq i).toQ := by fin_cases i <;> norm_num [L3094Wq, QR.toQ]
  exact h

theorem L3094Shape : L3094Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3094Hlo : ∀ i, ((L3094Lo i).toQ : ℝ) ≤ ((L3094Cq i).toQ : ℝ) := by
  intro i
  have h : (L3094Lo i).toQ ≤ (L3094Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3094Hhi : ∀ i, ((L3094Cq i).toQ : ℝ) ≤ ((L3094Hi i).toQ : ℝ) := by
  intro i
  have h : (L3094Cq i).toQ ≤ (L3094Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3094Hwlo : ∀ i, ((L3094Cq i).toQ : ℝ) - ((L3094Lo i).toQ : ℝ) ≤ ((L3094Wq i).toQ : ℝ) := by
  intro i
  have h : (L3094Cq i).toQ - (L3094Lo i).toQ ≤ (L3094Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3094Hwhi : ∀ i, ((L3094Hi i).toQ : ℝ) - ((L3094Cq i).toQ : ℝ) ≤ ((L3094Wq i).toQ : ℝ) := by
  intro i
  have h : (L3094Hi i).toQ - (L3094Cq i).toQ ≤ (L3094Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3094Ctx : NLCtx L3094Cert :=
  mkCtx L3094Cert L3094Hlo L3094Hhi L3094Hwlo L3094Hwhi

/-- **The packed terminal accepts `L3094`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3094Term : pCheckTerm L3094W L3094Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3094TermPos : ∀ x ∈ L3094Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3094Ctx) L3094W_le L3094W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3094Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3094Shape pshapes_len)
    L3094Shape hpos hfoldPS L3094Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3094Bank {x : Fin 6 → ℝ} (hx : x ∈ L3094Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3094TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3095 -/

def L3095Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3095Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3095Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3095Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3095Cert : NLICert6 := mkRad2Cert L3095Lo L3095Hi L3095Cq L3095Wq

def L3095W : Fin 6 → PInt := rad2W L3095Cert

theorem L3095W_le : ∀ i, (L3095Cert.wq i).toQ ≤ (L3095W i).toQ := rad2W_le _

theorem L3095W_nonneg : ∀ i, 0 ≤ (L3095Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3095Wq i).toQ := by fin_cases i <;> norm_num [L3095Wq, QR.toQ]
  exact h

theorem L3095Shape : L3095Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3095Hlo : ∀ i, ((L3095Lo i).toQ : ℝ) ≤ ((L3095Cq i).toQ : ℝ) := by
  intro i
  have h : (L3095Lo i).toQ ≤ (L3095Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3095Hhi : ∀ i, ((L3095Cq i).toQ : ℝ) ≤ ((L3095Hi i).toQ : ℝ) := by
  intro i
  have h : (L3095Cq i).toQ ≤ (L3095Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3095Hwlo : ∀ i, ((L3095Cq i).toQ : ℝ) - ((L3095Lo i).toQ : ℝ) ≤ ((L3095Wq i).toQ : ℝ) := by
  intro i
  have h : (L3095Cq i).toQ - (L3095Lo i).toQ ≤ (L3095Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3095Hwhi : ∀ i, ((L3095Hi i).toQ : ℝ) - ((L3095Cq i).toQ : ℝ) ≤ ((L3095Wq i).toQ : ℝ) := by
  intro i
  have h : (L3095Hi i).toQ - (L3095Cq i).toQ ≤ (L3095Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3095Ctx : NLCtx L3095Cert :=
  mkCtx L3095Cert L3095Hlo L3095Hhi L3095Hwlo L3095Hwhi

/-- **The packed terminal accepts `L3095`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3095Term : pCheckTerm L3095W L3095Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3095TermPos : ∀ x ∈ L3095Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3095Ctx) L3095W_le L3095W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3095Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3095Shape pshapes_len)
    L3095Shape hpos hfoldPS L3095Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3095Bank {x : Fin 6 → ℝ} (hx : x ∈ L3095Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3095TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3096 -/

def L3096Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3096Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3096Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3096Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3096Cert : NLICert6 := mkRad2Cert L3096Lo L3096Hi L3096Cq L3096Wq

def L3096W : Fin 6 → PInt := rad2W L3096Cert

theorem L3096W_le : ∀ i, (L3096Cert.wq i).toQ ≤ (L3096W i).toQ := rad2W_le _

theorem L3096W_nonneg : ∀ i, 0 ≤ (L3096Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3096Wq i).toQ := by fin_cases i <;> norm_num [L3096Wq, QR.toQ]
  exact h

theorem L3096Shape : L3096Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3096Hlo : ∀ i, ((L3096Lo i).toQ : ℝ) ≤ ((L3096Cq i).toQ : ℝ) := by
  intro i
  have h : (L3096Lo i).toQ ≤ (L3096Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3096Hhi : ∀ i, ((L3096Cq i).toQ : ℝ) ≤ ((L3096Hi i).toQ : ℝ) := by
  intro i
  have h : (L3096Cq i).toQ ≤ (L3096Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3096Hwlo : ∀ i, ((L3096Cq i).toQ : ℝ) - ((L3096Lo i).toQ : ℝ) ≤ ((L3096Wq i).toQ : ℝ) := by
  intro i
  have h : (L3096Cq i).toQ - (L3096Lo i).toQ ≤ (L3096Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3096Hwhi : ∀ i, ((L3096Hi i).toQ : ℝ) - ((L3096Cq i).toQ : ℝ) ≤ ((L3096Wq i).toQ : ℝ) := by
  intro i
  have h : (L3096Hi i).toQ - (L3096Cq i).toQ ≤ (L3096Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3096Ctx : NLCtx L3096Cert :=
  mkCtx L3096Cert L3096Hlo L3096Hhi L3096Hwlo L3096Hwhi

/-- **The packed terminal accepts `L3096`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3096Term : pCheckTerm L3096W L3096Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3096TermPos : ∀ x ∈ L3096Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3096Ctx) L3096W_le L3096W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3096Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3096Shape pshapes_len)
    L3096Shape hpos hfoldPS L3096Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3096Bank {x : Fin 6 → ℝ} (hx : x ∈ L3096Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3096TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3097 -/

def L3097Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3097Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3097Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3097Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3097Cert : NLICert6 := mkRad2Cert L3097Lo L3097Hi L3097Cq L3097Wq

def L3097W : Fin 6 → PInt := rad2W L3097Cert

theorem L3097W_le : ∀ i, (L3097Cert.wq i).toQ ≤ (L3097W i).toQ := rad2W_le _

theorem L3097W_nonneg : ∀ i, 0 ≤ (L3097Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3097Wq i).toQ := by fin_cases i <;> norm_num [L3097Wq, QR.toQ]
  exact h

theorem L3097Shape : L3097Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3097Hlo : ∀ i, ((L3097Lo i).toQ : ℝ) ≤ ((L3097Cq i).toQ : ℝ) := by
  intro i
  have h : (L3097Lo i).toQ ≤ (L3097Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3097Hhi : ∀ i, ((L3097Cq i).toQ : ℝ) ≤ ((L3097Hi i).toQ : ℝ) := by
  intro i
  have h : (L3097Cq i).toQ ≤ (L3097Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3097Hwlo : ∀ i, ((L3097Cq i).toQ : ℝ) - ((L3097Lo i).toQ : ℝ) ≤ ((L3097Wq i).toQ : ℝ) := by
  intro i
  have h : (L3097Cq i).toQ - (L3097Lo i).toQ ≤ (L3097Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3097Hwhi : ∀ i, ((L3097Hi i).toQ : ℝ) - ((L3097Cq i).toQ : ℝ) ≤ ((L3097Wq i).toQ : ℝ) := by
  intro i
  have h : (L3097Hi i).toQ - (L3097Cq i).toQ ≤ (L3097Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3097Ctx : NLCtx L3097Cert :=
  mkCtx L3097Cert L3097Hlo L3097Hhi L3097Hwlo L3097Hwhi

/-- **The packed terminal accepts `L3097`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3097Term : pCheckTerm L3097W L3097Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3097TermPos : ∀ x ∈ L3097Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3097Ctx) L3097W_le L3097W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3097Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3097Shape pshapes_len)
    L3097Shape hpos hfoldPS L3097Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3097Bank {x : Fin 6 → ℝ} (hx : x ∈ L3097Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3097TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3098 -/

def L3098Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3098Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3098Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3098Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3098Cert : NLICert6 := mkRad2Cert L3098Lo L3098Hi L3098Cq L3098Wq

def L3098W : Fin 6 → PInt := rad2W L3098Cert

theorem L3098W_le : ∀ i, (L3098Cert.wq i).toQ ≤ (L3098W i).toQ := rad2W_le _

theorem L3098W_nonneg : ∀ i, 0 ≤ (L3098Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3098Wq i).toQ := by fin_cases i <;> norm_num [L3098Wq, QR.toQ]
  exact h

theorem L3098Shape : L3098Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3098Hlo : ∀ i, ((L3098Lo i).toQ : ℝ) ≤ ((L3098Cq i).toQ : ℝ) := by
  intro i
  have h : (L3098Lo i).toQ ≤ (L3098Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3098Hhi : ∀ i, ((L3098Cq i).toQ : ℝ) ≤ ((L3098Hi i).toQ : ℝ) := by
  intro i
  have h : (L3098Cq i).toQ ≤ (L3098Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3098Hwlo : ∀ i, ((L3098Cq i).toQ : ℝ) - ((L3098Lo i).toQ : ℝ) ≤ ((L3098Wq i).toQ : ℝ) := by
  intro i
  have h : (L3098Cq i).toQ - (L3098Lo i).toQ ≤ (L3098Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3098Hwhi : ∀ i, ((L3098Hi i).toQ : ℝ) - ((L3098Cq i).toQ : ℝ) ≤ ((L3098Wq i).toQ : ℝ) := by
  intro i
  have h : (L3098Hi i).toQ - (L3098Cq i).toQ ≤ (L3098Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3098Ctx : NLCtx L3098Cert :=
  mkCtx L3098Cert L3098Hlo L3098Hhi L3098Hwlo L3098Hwhi

/-- **The packed terminal accepts `L3098`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3098Term : pCheckTerm L3098W L3098Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3098TermPos : ∀ x ∈ L3098Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3098Ctx) L3098W_le L3098W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3098Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3098Shape pshapes_len)
    L3098Shape hpos hfoldPS L3098Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3098Bank {x : Fin 6 → ℝ} (hx : x ∈ L3098Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3098TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3099 -/

def L3099Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3099Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3099Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3099Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3099Cert : NLICert6 := mkRad2Cert L3099Lo L3099Hi L3099Cq L3099Wq

def L3099W : Fin 6 → PInt := rad2W L3099Cert

theorem L3099W_le : ∀ i, (L3099Cert.wq i).toQ ≤ (L3099W i).toQ := rad2W_le _

theorem L3099W_nonneg : ∀ i, 0 ≤ (L3099Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3099Wq i).toQ := by fin_cases i <;> norm_num [L3099Wq, QR.toQ]
  exact h

theorem L3099Shape : L3099Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3099Hlo : ∀ i, ((L3099Lo i).toQ : ℝ) ≤ ((L3099Cq i).toQ : ℝ) := by
  intro i
  have h : (L3099Lo i).toQ ≤ (L3099Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3099Hhi : ∀ i, ((L3099Cq i).toQ : ℝ) ≤ ((L3099Hi i).toQ : ℝ) := by
  intro i
  have h : (L3099Cq i).toQ ≤ (L3099Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3099Hwlo : ∀ i, ((L3099Cq i).toQ : ℝ) - ((L3099Lo i).toQ : ℝ) ≤ ((L3099Wq i).toQ : ℝ) := by
  intro i
  have h : (L3099Cq i).toQ - (L3099Lo i).toQ ≤ (L3099Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3099Hwhi : ∀ i, ((L3099Hi i).toQ : ℝ) - ((L3099Cq i).toQ : ℝ) ≤ ((L3099Wq i).toQ : ℝ) := by
  intro i
  have h : (L3099Hi i).toQ - (L3099Cq i).toQ ≤ (L3099Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3099Ctx : NLCtx L3099Cert :=
  mkCtx L3099Cert L3099Hlo L3099Hhi L3099Hwlo L3099Hwhi

/-- **The packed terminal accepts `L3099`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3099Term : pCheckTerm L3099W L3099Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3099TermPos : ∀ x ∈ L3099Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3099Ctx) L3099W_le L3099W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3099Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3099Shape pshapes_len)
    L3099Shape hpos hfoldPS L3099Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3099Bank {x : Fin 6 → ℝ} (hx : x ∈ L3099Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3099TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3100 -/

def L3100Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3100Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3100Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3100Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3100Cert : NLICert6 := mkRad2Cert L3100Lo L3100Hi L3100Cq L3100Wq

def L3100W : Fin 6 → PInt := rad2W L3100Cert

theorem L3100W_le : ∀ i, (L3100Cert.wq i).toQ ≤ (L3100W i).toQ := rad2W_le _

theorem L3100W_nonneg : ∀ i, 0 ≤ (L3100Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3100Wq i).toQ := by fin_cases i <;> norm_num [L3100Wq, QR.toQ]
  exact h

theorem L3100Shape : L3100Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3100Hlo : ∀ i, ((L3100Lo i).toQ : ℝ) ≤ ((L3100Cq i).toQ : ℝ) := by
  intro i
  have h : (L3100Lo i).toQ ≤ (L3100Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3100Hhi : ∀ i, ((L3100Cq i).toQ : ℝ) ≤ ((L3100Hi i).toQ : ℝ) := by
  intro i
  have h : (L3100Cq i).toQ ≤ (L3100Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3100Hwlo : ∀ i, ((L3100Cq i).toQ : ℝ) - ((L3100Lo i).toQ : ℝ) ≤ ((L3100Wq i).toQ : ℝ) := by
  intro i
  have h : (L3100Cq i).toQ - (L3100Lo i).toQ ≤ (L3100Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3100Hwhi : ∀ i, ((L3100Hi i).toQ : ℝ) - ((L3100Cq i).toQ : ℝ) ≤ ((L3100Wq i).toQ : ℝ) := by
  intro i
  have h : (L3100Hi i).toQ - (L3100Cq i).toQ ≤ (L3100Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3100Ctx : NLCtx L3100Cert :=
  mkCtx L3100Cert L3100Hlo L3100Hhi L3100Hwlo L3100Hwhi

/-- **The packed terminal accepts `L3100`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3100Term : pCheckTerm L3100W L3100Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3100TermPos : ∀ x ∈ L3100Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3100Ctx) L3100W_le L3100W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3100Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3100Shape pshapes_len)
    L3100Shape hpos hfoldPS L3100Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3100Bank {x : Fin 6 → ℝ} (hx : x ∈ L3100Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3100TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3101 -/

def L3101Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3101Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3101Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3101Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3101Cert : NLICert6 := mkRad2Cert L3101Lo L3101Hi L3101Cq L3101Wq

def L3101W : Fin 6 → PInt := rad2W L3101Cert

theorem L3101W_le : ∀ i, (L3101Cert.wq i).toQ ≤ (L3101W i).toQ := rad2W_le _

theorem L3101W_nonneg : ∀ i, 0 ≤ (L3101Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3101Wq i).toQ := by fin_cases i <;> norm_num [L3101Wq, QR.toQ]
  exact h

theorem L3101Shape : L3101Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3101Hlo : ∀ i, ((L3101Lo i).toQ : ℝ) ≤ ((L3101Cq i).toQ : ℝ) := by
  intro i
  have h : (L3101Lo i).toQ ≤ (L3101Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3101Hhi : ∀ i, ((L3101Cq i).toQ : ℝ) ≤ ((L3101Hi i).toQ : ℝ) := by
  intro i
  have h : (L3101Cq i).toQ ≤ (L3101Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3101Hwlo : ∀ i, ((L3101Cq i).toQ : ℝ) - ((L3101Lo i).toQ : ℝ) ≤ ((L3101Wq i).toQ : ℝ) := by
  intro i
  have h : (L3101Cq i).toQ - (L3101Lo i).toQ ≤ (L3101Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3101Hwhi : ∀ i, ((L3101Hi i).toQ : ℝ) - ((L3101Cq i).toQ : ℝ) ≤ ((L3101Wq i).toQ : ℝ) := by
  intro i
  have h : (L3101Hi i).toQ - (L3101Cq i).toQ ≤ (L3101Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3101Ctx : NLCtx L3101Cert :=
  mkCtx L3101Cert L3101Hlo L3101Hhi L3101Hwlo L3101Hwhi

/-- **The packed terminal accepts `L3101`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3101Term : pCheckTerm L3101W L3101Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3101TermPos : ∀ x ∈ L3101Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3101Ctx) L3101W_le L3101W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3101Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3101Shape pshapes_len)
    L3101Shape hpos hfoldPS L3101Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3101Bank {x : Fin 6 → ℝ} (hx : x ∈ L3101Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3101TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3102 -/

def L3102Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3102Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3102Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3102Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3102Cert : NLICert6 := mkRad2Cert L3102Lo L3102Hi L3102Cq L3102Wq

def L3102W : Fin 6 → PInt := rad2W L3102Cert

theorem L3102W_le : ∀ i, (L3102Cert.wq i).toQ ≤ (L3102W i).toQ := rad2W_le _

theorem L3102W_nonneg : ∀ i, 0 ≤ (L3102Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3102Wq i).toQ := by fin_cases i <;> norm_num [L3102Wq, QR.toQ]
  exact h

theorem L3102Shape : L3102Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3102Hlo : ∀ i, ((L3102Lo i).toQ : ℝ) ≤ ((L3102Cq i).toQ : ℝ) := by
  intro i
  have h : (L3102Lo i).toQ ≤ (L3102Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3102Hhi : ∀ i, ((L3102Cq i).toQ : ℝ) ≤ ((L3102Hi i).toQ : ℝ) := by
  intro i
  have h : (L3102Cq i).toQ ≤ (L3102Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3102Hwlo : ∀ i, ((L3102Cq i).toQ : ℝ) - ((L3102Lo i).toQ : ℝ) ≤ ((L3102Wq i).toQ : ℝ) := by
  intro i
  have h : (L3102Cq i).toQ - (L3102Lo i).toQ ≤ (L3102Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3102Hwhi : ∀ i, ((L3102Hi i).toQ : ℝ) - ((L3102Cq i).toQ : ℝ) ≤ ((L3102Wq i).toQ : ℝ) := by
  intro i
  have h : (L3102Hi i).toQ - (L3102Cq i).toQ ≤ (L3102Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3102Ctx : NLCtx L3102Cert :=
  mkCtx L3102Cert L3102Hlo L3102Hhi L3102Hwlo L3102Hwhi

/-- **The packed terminal accepts `L3102`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3102Term : pCheckTerm L3102W L3102Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3102TermPos : ∀ x ∈ L3102Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3102Ctx) L3102W_le L3102W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3102Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3102Shape pshapes_len)
    L3102Shape hpos hfoldPS L3102Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3102Bank {x : Fin 6 → ℝ} (hx : x ∈ L3102Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3102TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3103 -/

def L3103Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3103Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3103Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3103Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3103Cert : NLICert6 := mkRad2Cert L3103Lo L3103Hi L3103Cq L3103Wq

def L3103W : Fin 6 → PInt := rad2W L3103Cert

theorem L3103W_le : ∀ i, (L3103Cert.wq i).toQ ≤ (L3103W i).toQ := rad2W_le _

theorem L3103W_nonneg : ∀ i, 0 ≤ (L3103Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3103Wq i).toQ := by fin_cases i <;> norm_num [L3103Wq, QR.toQ]
  exact h

theorem L3103Shape : L3103Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3103Hlo : ∀ i, ((L3103Lo i).toQ : ℝ) ≤ ((L3103Cq i).toQ : ℝ) := by
  intro i
  have h : (L3103Lo i).toQ ≤ (L3103Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3103Hhi : ∀ i, ((L3103Cq i).toQ : ℝ) ≤ ((L3103Hi i).toQ : ℝ) := by
  intro i
  have h : (L3103Cq i).toQ ≤ (L3103Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3103Hwlo : ∀ i, ((L3103Cq i).toQ : ℝ) - ((L3103Lo i).toQ : ℝ) ≤ ((L3103Wq i).toQ : ℝ) := by
  intro i
  have h : (L3103Cq i).toQ - (L3103Lo i).toQ ≤ (L3103Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3103Hwhi : ∀ i, ((L3103Hi i).toQ : ℝ) - ((L3103Cq i).toQ : ℝ) ≤ ((L3103Wq i).toQ : ℝ) := by
  intro i
  have h : (L3103Hi i).toQ - (L3103Cq i).toQ ≤ (L3103Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3103Ctx : NLCtx L3103Cert :=
  mkCtx L3103Cert L3103Hlo L3103Hhi L3103Hwlo L3103Hwhi

/-- **The packed terminal accepts `L3103`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3103Term : pCheckTerm L3103W L3103Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3103TermPos : ∀ x ∈ L3103Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3103Ctx) L3103W_le L3103W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3103Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3103Shape pshapes_len)
    L3103Shape hpos hfoldPS L3103Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3103Bank {x : Fin 6 → ℝ} (hx : x ∈ L3103Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3103TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
